"""The rules behind zeros/ on real values: the laws of real numbers and of the critical line on random numbers, and all grants together in one small made-up world. That world shows that they
don't contradict each other, not that they are true: for that there is only their source. Needs Chyp in PYTHONPATH."""
import functools
import os
import random
import sys
from fractions import Fraction as F

import pytest

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
pytest.importorskip('chyp.parser')
from theories import copies, terms       # noqa: E402
from zeros_in_lean import read_once       # noqa: E402

GRANTED = ['admissible_data', 'short_forms', 'composite_lifts', 'lift_sizes', 'seesaw', 'lift_losses', 'few_collisions', 'marked_lifts', 'hecke_divisors', 'level_lifts', 'poincare_series', 'poincare_moments', 'enough_forms', 'long_form_sizes', 'prime_sums', 'twist_losses', 'galois_representations', 'main_summands', 'twisting', 'good_lattices', 'lattice_terms', 'twist_measures', 'integral_measures', 'euler_factors', 'measure_values', 'twisted_lvalues', 'theta_norms', 'period_norms', 'selmer_lattices', 'lvalue_systems', 'tied_primes', 'twist_polynomials', 'roots_of_unity', 'twist_characters', 'local_defects', 'ribet_columns', 'auxiliary_primes', 'lift_denominators', 'twist_gluing', 'comparison_operators', 'hecke_values', 'auxiliary_forms', 'number_sizes', 'product_formula', 'height_products', 'twist_ratios', 'gram_determinants', 'completed_families', 'determinants', 'cleared_families', 'operators', 'lift_operators', 'bound_from_remainder', 'one_sided_criterion', 'functional_equation', 'zeta_zeros']
MINE = 'numbers/compared', 'numbers/estimates', 'zeros/plane', 'zeros/galois', 'zeros/values', 'zeros/systems', 'zeros/selmer', 'zeros/twisting', 'zeros/good_twists', 'numbers/heights', 'zeros/operators', 'zeros/lift_costs', 'zeros/index_places', 'zeros/covolumes', 'zeros/long_forms', 'zeros/composite', 'zeros/short_forms', 'zeros/enough_forms', 'zeros/comparison', 'zeros/riemann'


@functools.cache
def equations():
    """all rules and theorems of zeros/ and below that are about values, as terms"""
    import re
    names, reals = set(), set()
    for m in [f'granted/{g}' for g in GRANTED] + [f'{t}/{f}' for t in MINE for f in ('given', 'says')]:
        with open(os.path.join(HERE, m + '.chyp')) as f:
            new = {n + '_def' * (k == 'def') for k, n in re.findall(r'(?m)^(rule|def) (\S+)', f.read())}
        names |= new
        reals |= new if 'numbers/compared' in m else set()
    state = read_once([f'{t}/{f}' for t in MINE for f in ('given', 'says')])
    assert names <= set(state.rules)
    out = {}
    for n in names:
        r = state.rules[n]
        if not copies(r.lhs):
            a, b = terms(r.lhs)[0], terms(r.rhs)[0]
            if n not in reals or boxes(a) | boxes(b) <= set(WORLD):          # of what is proved about real numbers, only what zeros/ uses
                out[n] = a, b
    return out


def number(x):
    return x if isinstance(x, (int, F)) and not isinstance(x, bool) else 0


def point(x):
    return x if isinstance(x, tuple) and x[0] == 'point' else ('point', F(0), F(0))


HALF = F(1, 2)
on_the_line = lambda s: s[1] == HALF
WORLD = {
    'or': lambda a, b: a or b, 'and': lambda a, b: a and b, 'not': lambda a: not a, 'all': lambda: True,
    'upto': lambda a, b: number(a) <= number(b), 'real.add': lambda a, b: number(a) + number(b), 'real.sub': lambda a, b: number(a) - number(b),
    'real.times': lambda a, b: number(a) * number(b), 'real.zero': lambda: 0, 'real.one': lambda: 1, 'half': lambda: HALF,
    're': lambda s: point(s)[1], 'mirror': lambda s: ('point', 1 - point(s)[1], point(s)[2]), 'is.one': lambda s: point(s)[1:] == (1, 0),
    'even.negative': lambda s: point(s)[2] == 0 and point(s)[1] < 0 and point(s)[1] % 2 == 0,
    'zeta': lambda: 'zeta', 'principal': lambda x: x == 'zeta',
    'vanishes': lambda x, s: on_the_line(point(s)) and point(s)[2] % 2 == 1 or x == 'zeta' and WORLD['even.negative'](s),
    'case.for': lambda x, s: 'case', 'bounded': lambda w: True, 'data.for': lambda w: 'data',
    'dim': lambda d: 10, 'most.dim': lambda d: 9, 'scale': lambda d: 600, 'width': lambda d: 1201, 'error': lambda d: 3, 'main': lambda d: 7, 'rest': lambda d: 5,
    'enough': lambda d: 'few', 'spans': lambda d, t: 9 if t == 'few' else 2, 'count': lambda d, t: 11 * WORLD['how.many'](t), 'unfolded': lambda d: True, 'bad.rare': lambda d: True, 'target.bounded': lambda d: True, 'group.moment': lambda d: True,
    'near.isometry': lambda d: True, 'small.moment': lambda d: True, 'spreads': lambda d: True, 'chosen': lambda d, t: ('family', t), 'sources': lambda d, t: t, 'translated': lambda d, f: ('family', f), 'projected': lambda d, f: 'projected', 'short.sources': lambda d, f: True, 'from.translates': lambda d, f, t: f == t,
    'gains': lambda d: 4, 'gain.log': lambda d: 99, 'loose': lambda d: 1, 'allowed.loss': lambda d: 1, 'source.basis': lambda d: 'source', 'ramified.dim': lambda d: 11,
    'members': lambda d, y: WORLD['spans'](d, y[1]) if isinstance(y, tuple) and y[0] == 'family' else 0, 'independent': lambda d, y: True,
    'lifts': lambda d: 2, 'lift.gain': lambda d: F(7, 2), 'lift.loss': lambda d: 900, 'weight': lambda d: 100, 'short': lambda d: 500, 'good.twist': lambda d: 'twist', 'regular': lambda d, t: True,
    'sum.within': lambda f, a: number(f) <= number(a), 'prime.add': lambda f, g: number(f) + number(g), 'twist.error': lambda d: 3, 'cutoff': lambda d: 100, 'lift.budget': lambda d: 80,
    'share': lambda d: 10, 'local.loss': lambda d: 6, 'twist.loss': lambda d: 5, 'class.loss': lambda d: 4, 'group.loss': lambda d: 3, 'center.loss': lambda d: 2, 'lift.error': lambda d: 20,
    'summands': lambda d, p: 'summands', 'main.summands': lambda d, p, r: True, 'selmer.twist': lambda d, p, r: 'twist', 'auxiliary': lambda d, p, u: True, 'short.selmer': lambda d, p, r, u: True,
    'objects': lambda d, p, r: 'objects', 'size': lambda v: 1, 'radius': lambda v: 1, 'half.tiny': lambda v: 1, 'level': lambda v: 'level', 'primes': lambda v: 'primes', 'polynomials': lambda v: 'polynomials', 'roots.of.unity': lambda v: 'roots',
    'lattices': lambda d, p, r: 'lattices', 'lattice.rank': lambda d, i: 1, 'rows': lambda d: 1, 'order.size': lambda d, p: 1, 'field.places': lambda d: 1, 'few.places': lambda d, p: 4, 'base.loss': lambda d, p: 7, 'worst.summand': lambda l: 'summand',
    'global.term': lambda l, i: 1, 'place.terms': lambda l, i: 4, 'first.terms': lambda l, i: 2, 'local.most': lambda l, i: 1, 'start.value': lambda v, k: 0, 'system.bound': lambda v, k: 4, 'norm.gap': lambda v: 1,
    'system.within': lambda v, k, u, b: number(b) >= 3, 'one.ratio': lambda d, p, k, u, b: number(b) >= 3, 'worst.ratio': lambda d, p, v: 'ratio', 'worst.try': lambda d, p, v: 'twist', 'worst.rest': lambda d, p, v: 0,
    'exponents': lambda v, k: 2, 'turn.gap': lambda v, k: 1, 'measure': lambda d, k: 'measure', 'worst.measure': lambda d: 'ratio', 'measure.size': lambda d, k, u: 1, 'lvalue.size': lambda d, k, u: 1, 'twist.power': lambda d, k, u: 1,
    'value.scale': lambda d, k: 1, 'from.two': lambda d, k: True, 'no.twist': lambda d: 'none', 'worst.turn': lambda d, k: 'twist',
    **{n: lambda *a: True for n in ('good.lattices', 'good.systems', 'twist.measures', 'starts.well', 'whole.measure', 'takes.places', 'gives.ratios')},
    'twist.for': lambda v: 'twist', 'points.within': lambda v, x, b: number(b) >= 1, 'roots.within': lambda v, x, z, b: number(b) >= 2,
    **{n: lambda *a: True for n in ('lattices.fit', 'room.enough', 'values.fit', 'large.level', 'deep.level', 'tied', 'small.twist')},
    'ratio.within': lambda d, p, u, f: True, 'coprime.at': lambda d, p, u: True, 'denominators.within': lambda d, p, u, f: True, 'at': lambda t, p: 'twist', 'place.for': lambda d, t, e, f: 'place',
    'galois.known': lambda p: True, 'defects.bounded': lambda p: True, 'ribet.columns': lambda p: True, 'forms.tied': lambda p: True, 'root.chains': lambda p: True,
    'lift.within': lambda d, t, h: number(h) >= 0, 'chain.within': lambda d, t, h: number(h) >= 0, 'scalar.within': lambda d, z, t, w: number(w) >= 0,
    'fill': lambda d, y: ('rest', WORLD['members'](d, y)), 'fills': lambda d, y, z: z == ('rest', WORLD['members'](d, y)),
    'how.many': lambda z: 10 - z[1] if isinstance(z, tuple) and z[0] == 'rest' else WORLD['spans'](0, z[1]) if isinstance(z, tuple) and z[0] == 'family' else {'source': 20, 'basis': 10, 'lift ratios': 2, 'ratios': 20}.get(z if isinstance(z, str) else '', 1),
    'basis': lambda d: 'basis', 'lift.ratios': lambda d, t: 'lift ratios', 'pair.ratios': lambda d, t: 'ratios', 'turn.ratios': lambda d, t: 'ratios', 'ratio.size': lambda d: 5,
    'heights.within': lambda l, h: number(h) >= 0, 'each.product': lambda l: 'ones', 'modulus.power': lambda d, t, q: 'ones', 'chain.power': lambda d: 0, 'scalar.power': lambda z: 0,
    'join': lambda y, z: ('both', y, z), 'plain': lambda d: 'plain',
    # every family of numbers is 1 everywhere, so what is small is what is at least 0
    **{'each.' + n: lambda *a: 'ones' for n in ('times', 'one', 'inverse', 'power')}, **{n: lambda *a: 'ones' for n in ('clear', 'gram', 'chain.ratio', 'scalar.square', 'scalar', 'conjugate', 'determinant', 'operator.det', 'lift.gram', 'twist.values')},
    'nowhere.zero': lambda f: True, **{n: lambda *a: 'ones' for n in ('lift.ratio', 'twisted.det', 'plain.det', 'value.ratio', 'clear.det')}, 'worst.lift': lambda d, t, h: 'lift', 'defect': lambda d, t, j: 0,
    'far.cost': lambda d: 10, 'near.cost': lambda d: 20, 'value.cost': lambda d: 30, **{n + '.within': lambda f, a: number(a) >= 0 for n in ('multiplier', 'local', 'height')}, 'lengths.within': lambda d, z, s: number(s) >= 0,
    'prime.none': lambda: 0, 'prime.multiple': lambda n, e: number(n) * number(e), 'far.size': lambda f, c: 0, 'near.sizes': lambda f, c: number(c), 'index.part': lambda d, y, i: 0,
    'with.scalars': lambda d, z, t, m: 'matrix', 'products': lambda *a: 'matrix', 'index.change': lambda d, y, i: 'matrix', 'entries.whole': lambda m: True, 'twist.turned': lambda t: t, 'allowed': lambda d, t: True, 'clears': lambda d, t, x, m: True,
    **{n: lambda *a: 'operator' for n in ('follow', 'scaled', 'compared', 'clearing', 'pulled', 'middle')}, **{n: lambda *a: True for n in ('eigen.whole', 'keeps.apart', 'clears.projection', 'keeps.whole')}, 'eigen.within': lambda a, c: number(c) >= 0, 'stretches': lambda d, t, j, a, c: number(c) >= 0,
    'lifts.within': lambda d, f, b: number(b) >= 0, 'small.prime': lambda d, q: True, 'crowded': lambda d, q: True, 'level.place': lambda d, q: False, 'cost.at': lambda d, q: 1, 'allowed.at': lambda d, q: 2, 'collide': lambda d, q: 1,
    'loses': lambda d, q, s, e: number(e) >= 0, 'misses': lambda d, q, s, c: number(c) >= 0, 'divisible': lambda d, q: True, 'worst.place': lambda d: 'place', **{n + '.forms': lambda d, q: 'forms' for n in ('whole', 'marked', 'raised')},
    'covolume.within': lambda d, y, c: number(c) >= 0, 'index.within': lambda d, y, i: number(i) >= 0,
}
DEFINED = {'double': 'double_def', 'right': 'right_def', 'left': 'left_def', 'on.line': 'on.line_def', 'strip': 'strip_def', 'small.rest': 'small.rest_def'}


def value(t, given, world):
    if t[0] == 'v':
        return given[t[1]]
    if t[0] in DEFINED:
        return value(equations()[DEFINED[t[0]]][1], [value(x, given, world) for x in t[1:]], world)
    return world[t[0]](*(value(x, given, world) for x in t[1:]))


def boxes(t):
    return set() if t[0] == 'v' else {t[0]}.union(*map(boxes, t[1:]))


TRUTH = {'or', 'and', 'not'}


def free_truths(t, top=False):
    """the variables that stand for truth values"""
    if t[0] == 'v':
        return set()
    out = {x[1] for x in t[1:] if x[0] == 'v'} if t[0] in TRUTH else set()
    return out.union(*map(free_truths, t[1:]))


def reads(t):
    """the boxes that the value of t depends on"""
    out = boxes(t)
    return out.union(*(reads(equations()[DEFINED[b]][1]) for b in out & set(DEFINED)))


def broken(world, tries=1000):
    """the rules that are false in this world. A rule that reads no box that differs from WORLD has the same value as there, where every rule holds"""
    out, new = set(), {b for b in world if world[b] is not WORLD.get(b)}
    anything = lambda: rnd.choice([rnd.randint(-3, 3), F(rnd.randint(-9, 9), rnd.randint(1, 9)), 'zeta', 'chi', 'few', 'case', ('family', 'few'), ('rest', 0), ('rest', 9),
                                   ('point', rnd.choice([F(-2), F(0), F(1, 4), HALF, F(3, 4), F(1)]), F(rnd.randint(-9, 9)))])
    for n, (a, b) in equations().items():
        if new and not new & (reads(a) | reads(b)):
            continue
        rnd, truths = random.Random(n), free_truths(a) | free_truths(b)
        for _ in range(tries):
            given = [rnd.random() < .5 if i in truths else anything() for i in range(9)]
            if value(a, given, world) != value(b, given, world):
                out.add(n)
                break
    return out


def test_all_rules_are_read():
    assert len(equations()) > 50 and {'upto_any', 'upto_through', 'upto_times', 'upto_add', 'less.off', 'real.times_sub', 'real.one_times', 're_mirror', 'long_forms', 'riemann', 'upto_cancel', 'chosen_covolume'} <= set(equations())


def test_no_rule_contradicts_another():
    assert not broken(WORLD)


def test_a_zero_off_the_line_breaks_a_grant():
    """zeros at 3/4 and their mirror images at 1/4: the theorems fail, so a grant has to"""
    off = lambda x, s: WORLD['vanishes'](x, s) or point(s)[1] in (F(1, 4), F(3, 4)) and point(s)[2] > 0
    wrong = broken({**WORLD, 'vanishes': off})
    assert 'no_zero_right' in wrong and {'generalized_riemann', 'riemann'} <= wrong
    # with the bound for primes false in that case, it is the step from the main inequality that breaks
    wrong = broken({**WORLD, 'vanishes': off, 'bounded': lambda w: False})
    assert 'bound_from_remainder' in wrong and 'no_zero_right' not in wrong


@pytest.mark.parametrize('box, grant', [('galois.known', 'galois_known'), ('ribet.columns', 'columns_from_defects'), ('forms.tied', 'tie_from_galois'), ('root.chains', 'chains_from_galois')])
def test_large_denominators_need_a_broken_part(box, grant):
    """without one of its four conditions the lemma on denominators says nothing, so large denominators break the grant of that condition and what rests on it"""
    wrong = broken({**WORLD, box: lambda p: False, 'denominators.within': lambda d, p, u, f: False})
    assert grant in wrong and 'lift_denominators' in wrong and 'denominators_from_parts' not in wrong


def test_a_large_remainder_breaks_theorem_a_or_c():
    """if the main inequality is false for some data, short forms and long forms can't both be as granted"""
    wrong = broken({**WORLD, 'rest': lambda d: 10 ** 9})
    assert 'main_inequality' in wrong and wrong & {'chosen_covolume', 'product_formula', 'covolume_lengths'}


@pytest.mark.parametrize('box, grants', [('allowed', {'regular_allowed'}), ('clears', {'index_clears', 'scalar_clears'}), ('entries.whole', {'products_whole'})])
def test_a_large_gram_determinant_needs_a_broken_part(box, grants):
    """if Gram determinants are not small at the primes, the bound for them fails, and with it a fact about determinants or about what is integral"""
    large = {**WORLD, 'gram': lambda *a: 'large', 'each.times': lambda a, b: 'large' if 'large' in (a, b) else 'ones', 'each.inverse': lambda a: 'small' if a == 'large' else a,
             'determinant': lambda m: 'large' if m == 'products' else 'ones', 'products': lambda *a: 'products', 'local.within': lambda f, a: f != 'large' and number(a) >= 0,
             'entries.whole': lambda m: m != 'products'}
    assert {'index_local', 'products_whole'} <= broken(large)
    wrong = broken({**large, 'entries.whole': lambda m: box == 'entries.whole' and m != 'products', box: lambda *a: False})
    assert 'index_local' in wrong and grants & wrong


@pytest.mark.parametrize('box, grants', [('eigen.whole', {'keeps_eigen'}), ('keeps.whole', {'follow_keeps'}), ('keeps.apart', {'compared_keeps'}), ('clears.projection', {'clearing_works'})])
def test_a_large_operator_needs_a_broken_part(box, grants):
    """if the determinant of an operator that is made integral is not small at the primes, the lemma for it fails, and with it the fact about the one thing that is not as granted"""
    chain = 'keeps.apart', 'keeps.whole', 'eigen.whole'
    large = {**WORLD, 'each.times': lambda a, b: 'large' if 'large' in (a, b) else 'ones', 'operator.det': lambda a: 'large' if a == 'follow' else 'ones', 'follow': lambda a, b: 'follow',
             'twisted.det': lambda *a: 'large', 'local.within': lambda f, a: f != 'large' and number(a) >= 0}
    wrong = broken({**large, **{n: lambda *a: False for n in chain[chain.index(box) if box in chain else 1:]}, box: lambda *a: False})
    assert 'clear_works' in wrong and grants & wrong


@pytest.mark.parametrize('box, grants', [('lattices.fit', {'datum_fit'}), ('room.enough', {'datum_room'}), ('tied', {'tied_found'}), ('points.within', {'polynomials_found'}), ('roots.within', {'roots_found'}),
                                         ('small.twist', {'character_small'})])
def test_long_selmer_groups_need_a_broken_part(box, grants):
    """if a twist leaves Selmer groups long, the twisting theorem fails, and with it the step that should have made the one thing that is not as granted"""
    chain = 'room.enough', 'tied', 'points.within', 'roots.within', 'small.twist'
    wrong = broken({**WORLD, 'short.selmer': lambda *a: False, **{n: lambda *a: False for n in chain[chain.index(box) if box in chain else len(chain):]}, box: lambda *a: False})
    assert 'twist_short' in wrong and grants & wrong


def test_half_of_what_may_be_lost_is_lost_twice():
    """were more than half lost at the points, the roots of unity would not be good enough"""
    wrong = broken({**WORLD, 'radius': lambda v: 2, 'points.within': lambda v, x, b: number(b) >= 2, 'roots.within': lambda v, x, z, b: number(b) >= 3, 'small.twist': lambda v, u: False})
    assert {'twist_small', 'radius_small'} <= wrong and not wrong & {'tied_found', 'polynomials_found', 'roots_found', 'character_small'}


@pytest.mark.parametrize('dear, grant', [({'place.terms': lambda l, i: 100}, 'places_sum'), ({'place.terms': lambda l, i: 100, 'local.most': lambda l, i: 25}, 'local_small'),
                                         ({'place.terms': lambda l, i: 100, 'few.places': lambda d, p: 100}, 'places_few'), ({'global.term': lambda l, i: 100}, 'global_small')])
def test_a_dear_lattice_needs_a_broken_cost(dear, grant):
    """a lattice that costs more than is allowed need not fit, and then one of the bounds for its costs is false"""
    wrong = broken({**WORLD, **dear, 'lattices.fit': lambda *a: False})
    assert {'lattices_fit', grant} <= wrong and 'datum_fit' not in wrong


def test_a_dear_system_needs_a_broken_bound():
    """a system that bounds its ratio badly has a bound that is too large"""
    wrong = broken({**WORLD, 'system.bound': lambda v, k: 100, 'system.within': lambda v, k, u, b: number(b) >= 50, 'one.ratio': lambda d, p, k, u, b: number(b) >= 50, 'values.fit': lambda *a: False})
    assert {'values_fit', 'system_low', 'bound_parts'} <= wrong and not wrong & {'system_value', 'worst_ratio'}


@pytest.mark.parametrize('box, grant', [('starts.well', 'starts_from'), ('whole.measure', 'measure_whole'), ('takes.places', 'measure_takes'), ('gives.ratios', 'gives_from')])
def test_a_ratio_without_a_measure_needs_a_broken_property(box, grant):
    """if some ratio has no measure, then the function that should be one lacks a property that is granted"""
    wrong = broken({**WORLD, 'twist.measures': lambda d: False, box: lambda *a: False})
    assert {'measures_good', grant} <= wrong and 'worst_measure' not in wrong
    assert 'worst_measure' in broken({**WORLD, 'twist.measures': lambda d: False})


@pytest.mark.parametrize('far, grant', [(True, 'theta_size'), (False, 'period_size')])
def test_a_wrong_value_needs_a_broken_norm_formula(far, grant):
    """if a measure is twice as large at every twist as the ratio says, then the formula for its norm is false at that point, and only there"""
    wrong = broken({**WORLD, 'from.two': lambda d, k: far, 'measure.size': lambda d, k, u: 1 if u == 'none' else 2, 'gives.ratios': lambda *a: False})
    assert {'measure_gives', grant} <= wrong and not wrong & ({'theta_size', 'period_size', 'gives_from', 'lvalue_twist'} - {grant})


def test_a_measure_that_starts_at_zero_needs_an_lvalue_that_is_zero():
    """the value at the trivial character is 0 only if the L-value is"""
    wrong = broken({**WORLD, 'measure.size': lambda d, k, u: 0, 'lvalue.size': lambda d, k, u: 0, 'starts.well': lambda *a: False})
    assert {'measure_starts', 'lvalue_positive'} <= wrong and not wrong & {'starts_from', 'theta_size', 'period_size', 'lvalue_twist'}


@pytest.mark.parametrize('small, crowded, level, grant', [(True, True, False, 'marked_loses'), (True, False, False, 'near_loses'), (False, True, True, 'raised_loses'), (False, False, False, 'far_loses')])
def test_a_prime_that_loses_too_much_breaks_its_own_grant(small, crowded, level, grant):
    """if composite lifts are not divisible enough at a prime, then the grant for this kind of prime is false, and not those for the others"""
    wrong = broken({**WORLD, 'small.prime': lambda d, q: small, 'crowded': lambda d, q: crowded, 'level.place': lambda d, q: level, 'collide': lambda d, q: 5 if crowded else 1, 'loses': lambda d, q, s, e: number(e) >= 3, 'divisible': lambda d, q: False})
    assert {'lift_divides', grant} <= wrong and not wrong & ({'marked_loses', 'near_loses', 'raised_loses', 'far_loses', 'lift_enough', 'collide_low', 'cost_allowed'} - {grant})


def test_a_long_image_needs_a_long_lift_or_a_broken_seesaw():
    """if the images of short forms are too long, then the composite lift is, or the seesaw identity is false"""
    long = {'lengths.within': lambda d, z, s: number(s) >= 99 if z == 'projected' else number(s) >= 0}
    assert 'seesaw_length' in broken({**WORLD, **long}) and 'projected_length' in broken({**WORLD, **long})
    wrong = broken({**WORLD, **long, 'lifts.within': lambda d, f, b: number(b) >= 98})
    assert {'projected_length', 'lift_size'} <= wrong and 'seesaw_length' not in wrong
