"""In which order pieces of code are written, and how one gets to the next: x86/layout.py and prelude/compiler/layout.chyp."""
from collections import Counter
from random import Random

from byssus.backed import as_list, backend, items
from byssus.x86.layout import MANY, after


def function(r, most):
    """Pieces, each with the number of its inputs and up to two that come after it. 1 is the first one."""
    n = r.randint(1, 8)
    return {k: (min(r.randint(0, most), 15 if k == 1 else 17), [r.randint(1, n) for _ in range(r.choice([0, 1, 1, 2, 2, 2]))], r.random() < .5) for k in range(1, n + 1)}


def written(pieces, r):
    """All that is written, with ('piece', k) where a piece begins, where its inputs are, and what it hands on. The pieces that are only a test too."""
    count, _, _ = pieces[1]
    k, regs = 1, [5, 4, 3, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 1][:count]
    state = as_list([(1, as_list(regs))]), (0, (as_list([1]), 0))
    lines, given, bare = [('piece', 1)], {}, set()
    while True:
        _, to, test = pieces[k]
        if len(to) == 2 and test:
            bare.add(k)

        def something():
            return ('r', r.choice(regs)) if regs and (k in bare or r.random() < .8) else ('n', r.randint(0, 9))
        given[k] = [[('r', regs[i]) if i < len(regs) and r.random() < .7 else something() for i in range(pieces[p][0])] for p in to]
        with backend('both'):
            found = after(k, as_list((p, as_list(ops)) for p, ops in zip(to, given[k])), int(k in bare), state)
        if found == MANY:
            return MANY
        more, (state, following) = found
        lines += items(more)
        if following == 0:
            return lines, {p: items(rs) for p, rs in items(state[0])}, given, bare
        k, regs = following[0], items(following[1])
        lines.append(('piece', k))


def test_each_piece_finds_its_inputs():
    seen, r = Counter(), Random(1)
    for _ in range(400):
        pieces = function(r, r.choice([3, 3, 15, 17]))
        found = written(pieces, r)
        if found == MANY:
            seen[MANY] += 1
            continue
        lines, inputs, given, bare = found
        begins = {k: i for i, (word, k) in enumerate(lines) if word == 'piece'}
        assert sum(word == 'piece' for word, _ in lines) == len(begins)      # each one is there once
        reached, todo = set(), [1]
        while todo:
            k = todo.pop()
            if k not in reached:
                reached.add(k)
                todo += pieces[k][1]
        assert set(begins) == reached

        # a label is needed for every place that a jump goes to
        named = [x for word, x in lines if word == 'name']
        assert len(set(named)) == len(named)

        def place(to):
            return begins[to[1]] if to[0] == 'at' else lines.index(('label', to))

        def follow(i, at):
            """Go on from here, up to the next piece."""
            while True:
                word, x = lines[i]
                if word == 'piece':
                    return x, at
                if word == 'all':
                    at = {**at, **{to: at[o[1]] if o[0] == 'r' else o for to, o in items(x)}}
                elif word == 'jump':
                    assert x[1] == 1 or x[1] in named
                    i = place(x)
                    continue
                elif word == 'again':            # the test of a piece that is written already, in place of a jump there
                    assert x[0] in bare and x[1] == second[x[0]] and given[x[0]][0] == [('r', n) for n in inputs[pieces[x[0]][1][0]]]
                    return x[0], at
                else:
                    assert word in ('name', 'label')
                i += 1
        second = {}
        for k in begins:
            for i in range(begins[k] + 1, len(lines)):
                if lines[i][0] == 'piece':
                    break
                if lines[i][0] == 'unless':
                    second[k] = lines[i][1]
                    break
        for k, i in begins.items():
            to = pieces[k][1]
            at = {n: ('was in', n) for n in range(1, 16)}
            ways = [i + 1] if len(to) == 1 else [next(j for j in range(i, len(lines)) if lines[j][0] == 'unless') + 1, place(second[k])] if to else []
            for p, ops, start in zip(to, given[k], ways):
                there, regs = follow(start, at)
                assert there == p and len(set(inputs[p])) == len(inputs[p]) == pieces[p][0]
                assert [regs[n] for n in inputs[p]] == [('was in', o[1]) if o[0] == 'r' else o for o in ops]
        seen.update(word for word, _ in lines)
    assert min(seen[w] for w in ('all', 'jump', 'again', 'label', MANY)) > 10


def test_a_loop():
    """1 is the test of a loop, 2 its body, 3 what comes after it. The body falls through from the test, and has the test once more at its end."""
    state = as_list([(1, as_list([5]))]), (0, (as_list([1]), 0))
    in_5 = as_list([('r', 5)])
    with backend('both'):
        lines, (state, following) = after(1, as_list([(2, in_5), (3, in_5)]), 1, state)
        assert items(lines) == [('name', 3), ('unless', ('at', 3)), ('name', 2)] and following == (2, as_list([5]))
        lines, (state, following) = after(2, as_list([(1, in_5)]), 0, state)
        assert items(lines) == [('again', (1, ('at', 3)))] and following == (3, as_list([5]))
        assert after(3, 0, 0, state)[0] == 0
