"""proving.py: the proof that a specialized program does what the program it came from does, in both languages.

Chyp checks the proofs, so a wrong step is refused there. What is left to test is that a proof is found, and that what the file only states is right,
which `byssus check` does by running it."""
import random
import re
from pathlib import Path
import shutil

import pytest

from byssus import proving
from byssus.backed import as_list, backend, items
from byssus.check import check_file
from byssus.loader import load
from byssus.prove import ProofFailed, proof_text
from byssus.runtime import Runtime, deeply
from byssus.specialize import PRELUDE, export, with_supercompiler
from byssus.values import Name


@pytest.fixture(autouse=True)
def compared():
    with backend('both'):
        yield


EXAMPLES = Path(__file__).resolve().parent.parent / 'examples'
HEAD = '''import lib.run
import lib.pure.wires
import lib.bits
gen symsize : 1 -> 1
gen symbyte : 2 -> 1
'''


@pytest.fixture
def proved(tmp_path):
    def go(text, name, *known, runs=False, whole=False, quotes=(), head=HEAD):
        if not (tmp_path / 'lib').exists():
            (tmp_path / 'lib').symlink_to(PRELUDE)
        gens = [f'gen {n} : 0 -> 1\n' for n in (*(f'quote.{q}' for q in quotes), *sorted(set(re.findall(r'n\.\d+', text))))]
        (tmp_path / 'some.chyp').write_text(head + ''.join(gens) + text)
        prog = load(str(tmp_path / 'some.chyp'))
        assert not prog.errors, prog.errors
        rt = with_supercompiler(prog, whole)
        module = deeply(lambda: export(rt, name, list(known), 'out', runs, whole))
        (tmp_path / 'out.chyp').write_text(module.text('made by a test'))
        made = deeply(lambda: proof_text(prog, Runtime(prog), module, 'about', 'some', name, list(known)))
        path = tmp_path / 'out_proof.chyp'
        path.write_text(made)
        r = check_file(str(path))
        assert r.ok and r.assumed == [], (r.errors, [p for p in r.proofs if not p.ok], made)
        assert {p.name for p in r.proofs} >= {'out_def', 'out_meaning'}
        return made
    return go


LOOP = '''gen f : 2 -> 1
def f.end = snd
def f.go = copy ; fst * snd ; (id * n.1 ; sub) * (id * n.3 ; mul) ; f
def f = copy * id ; id * cons ; (id * quote.f.go * quote.f.end ; ite) * id ; run
'''


def test_a_loop_with_a_known_count(proved):
    made = proved(LOOP, 'f', 3, quotes=('f.end', 'f.go'))
    assert 'theorem out_def' in made and 'theorem out_meaning : out = n.3 * id ; f' in made


def test_a_loop_with_an_unknown_count_has_branches(proved):
    made = proved(LOOP + 'def g = sw ; f\n', 'g', 5, quotes=('f.end', 'f.go'))
    assert 'rewrite choose_out_then' in made and '_arg' in made and 'comp_ite' in made


def test_a_definition_of_one_input_gets_the_known_part_in_a_pair(proved):
    made = proved('def f = copy ; fst * snd ; add\n', 'f', 4)
    assert 'theorem out_meaning : out = n.4 * id ; cons ; f' in made


def test_several_results_come_in_one(proved):
    made = proved('def f = id * copy ; sw * id ; id * add\n', 'f', 4)
    assert '; f ; cons' in made


def test_a_known_pair_gets_a_name_and_is_taken_apart_by_a_proof(proved):
    made = proved('def f = copy * id ; fst * (snd ; fst) * id ; id * add ; add\n', 'f', (1, (2, 0)))
    assert 'def val1 = n.2 * n.0 ; cons' in made and 'def val2 = n.1 * val1 ; cons' in made and 'gen val' not in made
    assert 'rewrite fst_val2' in made and 'rewrite snd_val2' in made


def test_a_pair_is_a_pair(proved):
    assert 'rewrite pairp_val1' in proved('def f = pairp * id ; add\n', 'f', (1, 2))
    assert 'rule pairp_n.3' in proved('def f = pairp * id ; add\n', 'f', 3)


@pytest.mark.parametrize('box', ['add', 'sub', 'mul', 'div', 'mod', 'lt', 'eq'])
@pytest.mark.parametrize('known', [(7, 2), (0, 0), (-7, 2), ('a', 3), ((1, 2), (1, 2))])
def test_what_a_box_gives_on_known_values(proved, box, known):
    """The file states it as a rule, and `byssus check` runs it."""
    made = proved(f'def f = (copy ; fst * snd ; {box}) * id ; cons\n', 'f', known)
    assert f'rule {box}_' in made


@pytest.mark.parametrize('box', ['band', 'bor', 'bxor', 'shl', 'shr', 'wrap'])
def test_what_a_box_about_bits_gives(proved, box):
    proved(f'def f = (copy ; fst * snd ; {box}) * id ; cons\n', 'f', (12, 5))


MEMORY = ((0, 8), 513), (((8, 8), 7), 0)


@pytest.mark.parametrize('known', [((1, 1), MEMORY), ((0, 8), MEMORY), ((4, 8), MEMORY), ((16, 8), MEMORY), ((0, 0), 'a')])
def test_reading_memory(proved, known):
    assert 'rule peek_val' in proved('def f = (copy ; fst * snd ; peek) * id ; cons\n', 'f', known)


@pytest.mark.parametrize('known', [(((1, 1), 5), MEMORY), (((0, 8), 0), MEMORY), (((0, 0), 5), ('a', MEMORY)), (((6, 4), 'a'), MEMORY)])
def test_writing_memory(proved, known):
    assert 'rule poke_val' in proved('def f = (copy ; fst * snd ; poke) * id ; cons\n', 'f', known)


@pytest.mark.parametrize('box', ['pairp', 'fst', 'snd', 'symsize', 'body'])
@pytest.mark.parametrize('known', [3, 'some', (1, 'b')])
def test_boxes_of_one_input(proved, box, known):
    proved(f'def f = {box} * id ; cons\n', 'f', known)


@pytest.mark.parametrize('i', [0, 3, 4, -1])
def test_a_letter_of_a_word(proved, i):
    proved('def f = (copy ; fst * snd ; symbyte) * id ; cons\n', 'f', ('some', i))


@pytest.mark.parametrize('key', ['a', 'b', 'c'])
def test_looking_something_up(proved, key):
    proved('def f = (copy ; fst * snd ; assoc) * id ; cons\n', 'f', (key, (('a', 5), (('b', (6, 7)), 0))))


def test_only_a_known_test_that_is_not_0_or_1_needs_a_rule(proved):
    text = 'def f = (id * n.1 ; mul) * copy ; id * (id * n.1 ; add) * id ; ite\n'
    assert 'rule true_n.5' in proved(text, 'f', 5)
    for n in (0, 1):
        made = proved(text, 'f', n)
        assert 'rule true_' not in made


def test_a_program_that_is_put_together(proved):
    """partial application, one after another"""
    text = '''def more = add
def twice = n.2 * id ; mul
def f = ((quote.more * id ; pev) * quote.twice ; comp) * id ; run
'''
    made = proved(text, 'f', 3, quotes=('more', 'twice'))
    assert 'run_pev' in made and 'run_comp' in made and 'run_quote_more' in made


def test_a_known_program(proved):
    text = '''def twice = n.2 * id ; mul
def f = copy * id ; id * run ; run
'''
    made = proved(text, 'f', ('call', Name('twice')), quotes=('twice',))
    assert 'copy_quote' not in made and 'dup_quote.twice' in made


def test_what_may_never_end_is_not_dropped(proved):
    """an unknown program is run, and nobody looks at what it gives"""
    made = proved('def f = (id * n.1 ; add) * run ; id * del\n', 'f', 3)
    assert 'run ; del' in made and 'drop_run' not in made and 'del_run' not in made


def test_a_loop_that_nobody_looks_at_is_not_dropped(proved):
    """f never ends if its count is below 0"""
    made = proved(LOOP + 'def g = id * f ; id * del\n', 'g', 5, quotes=('f.end', 'f.go'))
    assert 'drop_f' not in made


def test_programs_whose_results_nobody_looks_at_come_in_one_order(proved):
    for ends in ('del * del * id', 'id * del * del', 'del * id * del'):
        proved(f'def f = (id * n.1 ; add) * run * (sw ; run) ; {ends}\n', 'f', 3)


def test_a_definition_is_opened_and_not_copied_or_dropped(proved):
    text = '''def g = (id * n.3 ; add) ; copy ; mul
def f = id * (copy ; g * g ; copy * copy ; id * mul * del) ; add * id ; mul
'''
    made = proved(text, 'f', 3)
    assert 'dup_g' not in made and 'drop_g' not in made


def test_a_loop_with_a_known_count_after_an_unknown_test(proved):
    text = LOOP + '''def one = copy ; fst * snd ; f
def g = id * copy * id ; sw * id * id ; id * id * sw ; id * cons * id ; id * id * del ; id * quote.one * quote.one * id ; (ite * id) ; run
'''
    made = proved(text, 'g', 3, quotes=('f.end', 'f.go', 'one'))
    assert 'run_quote_f.go_def' in made


def test_a_rule_that_the_source_has_is_not_made_again(proved):
    text = 'def f = (copy ; add) * id ; add\nrule add_n.3_n.3 : n.3 * n.3 ; add = n.6\n'
    made = proved(text, 'f', 3)
    assert 'rule add_n.3' not in made and 'by add_n.3_n.3' in made


def test_a_known_pair_gets_a_name_that_the_source_does_not_have(proved):
    made = proved('def val1 = n.5\ndef f = (copy ; fst * snd ; add) * id ; add\n', 'f', (1, 2))
    assert 'def val2 = n.1 * n.2 ; cons' in made


def test_names_of_other_definitions_may_have_dots(proved):
    assert 'some.thing_def' in proved('def some.thing = add\ndef f = some.thing\n', 'f', 3)


def test_why_there_is_no_proof(proved):
    text = '''def twice = n.2 * id ; mul
def f = (fst ; dyn) * id ; cons
'''
    with pytest.raises(ProofFailed, match='takes a quoted program apart'):
        proved(text, 'f', ('call', Name('twice')), quotes=('twice',))
    with backend('python'), pytest.raises(ProofFailed, match='too large'):
        proved('gen g : 1 -> 1\ndef g = (id * n.1 ; add) ; g\ndef f = id * copy ; id * g * id ; id * del * id ; add\n', 'f', 3)


def test_a_proof_that_is_not_found_is_not_written():
    """`squares` with everything around it specialized too: the two sides end up different"""
    with backend('python'), pytest.raises(ProofFailed, match='end up different'):
        prog = load(str(EXAMPLES / 'basics' / 'squares.chyp'))
        module = deeply(lambda: export(with_supercompiler(prog, True), 'squares', [3], 'out', False, True))
        deeply(lambda: proof_text(prog, Runtime(prog), module, 'about', 'squares', 'squares', [3]))


# ---------- are two diagrams the same?
def diagram(boxes, ins, outs):
    """Boxes as (label, ins, outs), numbered in the order in which they stand."""
    made = as_list((100 + i, (l, (as_list(a), as_list(b)))) for i, (l, a, b) in enumerate(boxes))
    return 1000, (made, (as_list(ins), as_list(outs)))


def shuffled(boxes, ins, outs, rng):
    wires = {w for _, a, b in boxes for w in (*a, *b)} | {*ins, *outs}
    to = dict(zip(sorted(wires), rng.sample(range(1, 900), len(wires))))
    moved = [(l, [to[w] for w in a], [to[w] for w in b]) for l, a, b in boxes]
    rng.shuffle(moved)
    return diagram(moved, [to[w] for w in ins], [to[w] for w in outs])


ONE = [('copy', [1], [2, 3]), ('add', [2, 4], [5]), (('value', 7), [], [4]), ('mul', [3, 5], [6]), (('value', 1), [], [7]), ('del', [7], []),
       (('value', 2), [], [8]), ('del', [8], [])]


def test_the_same_diagram_whatever_the_numbers():
    rng = random.Random(3)
    g = diagram(ONE, [1], [6])
    for _ in range(30):
        assert proving.same(g, shuffled(ONE, [1], [6], rng)) == 1


@pytest.mark.parametrize('i, box', [(0, ('copy', [1], [3, 2])), (1, ('add', [4, 2], [5])), (1, ('sub', [2, 4], [5])), (2, (('value', 8), [], [4])),
                                    (4, (('value', 2), [], [7])), (6, (('value', 1), [], [8]))])
def test_another_diagram(i, box):
    other = [*ONE]
    other[i] = box
    g, h = diagram(ONE, [1], [6]), diagram(other, [1], [6])
    assert proving.same(g, h) == 0 and proving.same(h, g) == 0 and proving.same(h, h) == 1


def test_what_hangs_on_nothing_counts():
    g, more = diagram(ONE, [1], [6]), diagram([*ONE, (('value', 9), [], [9]), ('del', [9], [])], [1], [6])
    assert proving.same(g, more) == 0 and proving.same(more, g) == 0


def test_boxes_without_wires():
    def g(*labels):
        return diagram([(l, [], []) for l in labels], [], [])
    assert proving.same(g('a', 'b', 'a'), g('b', 'a', 'a')) == 1 and proving.same(g('a', 'b', 'a'), g('b', 'a', 'b')) == 0


def test_the_border_counts():
    g = diagram([('add', [1, 2], [3])], [1, 2], [3])
    assert proving.same(g, diagram([('add', [1, 2], [3])], [2, 1], [3])) == 0
    assert proving.same(diagram([], [1, 2], [1, 2]), diagram([], [1, 2], [2, 1])) == 0
    assert proving.same(diagram([], [1, 2], [1, 2]), diagram([], [5, 3], [5, 3])) == 1
    assert proving.same(diagram([], [1], [1]), diagram([], [1, 2], [1, 2])) == 0


# ---------- erasing
def test_the_half_of_a_known_pair():
    pair = 'S', ('pair', (1, ('pair', (2, 3))))
    assert proving.half(pair, 'fst') == ('S', 1) and proving.half(pair, 'snd') == ('S', ('pair', (2, 3)))
    assert proving.half(('S', 5), 'fst') == ('S', 0) and proving.half(('D', 1), 'snd') == ('snd', ('D', 1))


def test_two_ways_to_quote_one_program():
    a, b = (('pair', (('quote', (how, 'f')), 1)) for how in ('call', 'mcall'))
    assert proving.worked_out('eq', a, b) == (1, 1) and proving.worked_out('eq', a, 1) == (1, 0)


def test_a_value_of_two_wires_is_erased_when_nobody_uses_either():
    boxes = [(('value', 1), [], [1]), ('copy', [1], [2, 3]), ('del', [2], [])]
    assert proving.erased(diagram(boxes, [], [3])) == 1
    assert proving.erased(diagram([*boxes, ('del', [3], [])], [], [])) == 2


def text_of(steps):
    return bytes(reversed(items(proving.lines(as_list(steps), 0, 0, 0)))).decode()


def test_erasing_is_one_step_and_names_each_rule_once():
    drop, copy = ('drop', ('value', 1)), ('law', ('copy', ('del', ('l', 0))))
    g = [diagram([(('value', 1), [], [i]) for i in range(1, n + 1)] + [('del', [i], []) for i in range(1, n + 1)], [], []) for n in (2, 1, 0)]
    assert text_of([(drop, g[0]), (copy, g[1]), (drop, g[2])]) == '\n= id0 by simp(+nodefs, +nobound, drop_n.1, copy_del_l)'
    assert text_of([(drop, g[2])]) == '\n= id0 by drop_n.1'


def test_wires_alone():
    for ins, outs, text in (([], [], 'id0'), ([1], [1], 'id'), ([1, 2, 3], [1, 2, 3], 'id * id * id'), ([1, 2], [2, 1], 'sw')):
        assert bytes(reversed(items(proving.term(diagram([], ins, outs), 0, 0)))).decode() == text


def test_erasing_many_boxes_stops_before_simp_does():
    """`simp` gives up after 255 rewrites, and says nothing."""
    boxes = [b for i in range(260) for b in ((('value', 1), [], [i + 1]), ('del', [i + 1], []))]
    k = 'drop', ('value', 1)
    steps = as_list((k, diagram(boxes[2 * i:], [], [])) for i in range(1, 261))
    text = text_of(items(steps))
    assert text.count('simp(') == 1 and text.count(' by drop_n.1') == 260 - 250


def test_copies_are_put_in_one_order():
    rng = random.Random(5)
    ends = [('sub', [11, 12], [21]), ('mul', [13, 14], [22]), ('cons', [21, 22], [23])]
    found = []
    for _ in range(12):
        todo, boxes, n = [1], [], 50
        while len(todo) < 4:
            w = todo.pop(rng.randrange(len(todo)))
            boxes.append(('copy', [w], [n, n + 1]))
            todo += [n, n + 1]
            n += 2
        to = dict(zip(todo, rng.sample([11, 12, 13, 14], 4)))
        boxes = [(l, a, [to.get(w, w) for w in b]) for l, a, b in boxes]
        g = diagram(boxes + ends, [1], [23])
        while type(r := proving.untidy(g)) is tuple:
            g = r[1]
        found.append(g)
    assert all(proving.same(found[0], g) for g in found)
