"""What a compiled function still needs, when it gives memory back, and which sums always fit. write.py asks, and writes the instructions.

A value is the number of a Var, and what an instruction works on is ('v', value) or ('n', constant). Lists end in 0. The pieces of a
function are numbered from 1, and 0 is outside of it. The rest is said at each function that has @backed.

prelude/compiler/holding.chyp is made from the functions below the line, by a translator that isn't published. So they only use what the
translator from Python to Chyp knows. For tables see unread.py: what is not there is 0, and an older form of a table is never used again.
"""
from __future__ import annotations

from ..backed import backed
from ..unread import get, put

FILE = '../prelude/compiler/holding.chyp'
AS_IS = (lambda v: v), (lambda v: v)


# ------------------------------------------------------------ from here on also in Chyp
def has(x, l):
    while type(l) is tuple:
        if l[0] == x:
            return 1
        l = l[1]
    return 0


def size(l):
    n = 0
    while type(l) is tuple:
        n = n + 1
        l = l[1]
    return n


def onto(l, rest):
    while type(l) is tuple:
        rest = (l[0], rest)
        l = l[1]
    return rest


def numbered(l, n, t):
    while type(l) is tuple:
        t = put(l[0], n, t)
        l = l[1]
    return t


# ---------- which values does anybody need?
# the values among these operands, before the others
def values(l, rest):
    while type(l) is tuple:
        if l[0][0] == 'v':
            rest = (l[0][1], rest)
        l = l[1]
    return rest


def all_lead(l, made, t):
    while type(l) is tuple:
        t = put(l[0], values(made, get(l[0], t)), t)
        l = l[1]
    return t


# s is (what is needed for sure, what each value is made from)
def step_needs(steps, s):
    while type(steps) is tuple:
        outs = steps[0][0]
        if steps[0][1][1]:
            s = ((outs[0], s[0]) if type(outs) is tuple else values(steps[0][1][0], s[0]), s[1])
        s = (s[0], all_lead(outs, steps[0][1][0], s[1]))
        steps = steps[1]
    return s


def exit_needs(exits, pieces, s):
    while type(exits) is tuple:
        given = exits[0][1]
        if exits[0][0] == 0:
            s = (values(given, s[0]), s[1])
        else:
            wants = get(exits[0][0], pieces)
            t = s[1]
            while type(wants) is tuple:
                if type(given) is tuple:
                    t = put(wants[0], values((given[0], 0), get(wants[0], t)), t)
                    given = given[1]
                wants = wants[1]
            s = (s[0], t)
        exits = exits[1]
    return s


def kinds_lead(pairs, t):
    while type(pairs) is tuple:
        t = put(pairs[0][0], values((pairs[0][1], 0), get(pairs[0][0], t)), t)
        pairs = pairs[1]
    return t


def inputs_of(pieces):
    t = 0
    n = 1
    while type(pieces) is tuple:
        t = put(n, pieces[0][0], t)
        n = n + 1
        pieces = pieces[1]
    return t


def reach(todo, leads):
    seen = 0
    out = 0
    while type(todo) is tuple:
        v = todo[0]
        todo = todo[1]
        if get(v, seen) == 0:
            seen = put(v, 1, seen)
            out = (v, out)
            todo = onto(get(v, leads), todo)
    return out


# The values that are needed. A piece is (inputs, (steps, (exits, (what its test compares, kinds)))). A step is (what it makes, (what it
# works on, whether it has to run anyway)), an exit (which piece, what it gets), and kinds are (word, the kind it has)
@backed(FILE, 'holding.needed', AS_IS)
def needed(pieces, sure):
    s = (sure, 0)
    wants = inputs_of(pieces)
    while type(pieces) is tuple:
        p = pieces[0][1]
        s = exit_needs(p[1][0], wants, step_needs(p[0], s))
        s = (values(p[1][1][0], s[0]), kinds_lead(p[1][1][1], s[1]))
        pieces = pieces[1]
    return reach(s[0], s[1])


# ---------- which inputs are never at the end of the range?
def offsets(pieces):
    t = 0
    n = 1
    k = 1
    while type(pieces) is tuple:
        t = put(k, n, t)
        n = n + size(pieces[0][0])
        k = k + 1
        pieces = pieces[1]
    return t


# the place of an input among all inputs of all pieces, or 0
def place(v, l, at):
    while type(l) is tuple:
        if l[0] == v:
            return at
        at = at + 1
        l = l[1]
    return 0


# One way to an input: 1 if it is surely not at this end, 0 if it may be, or the place of the input that it comes from, and 1 more
def way_in(o, own, at, side, end):
    if o[0] == 'n':
        return 0 if o[1] == end else 1
    if o[1] == side:
        return 1
    n = place(o[1], own, at)
    return n + 1 if n else 0


def ways_out(given, wants, to, own, at, side, end, t):
    while type(given) is tuple:
        if type(wants) is tuple:
            t = put(to, (way_in(given[0], own, at, side, end), get(to, t)), t)
            wants = wants[1]
        to = to + 1
        given = given[1]
    return t


# the ways to each input, for one end. `sides` are the values that are known not to be there on the first way out of a piece
def all_ways(pieces, wants, starts, end, which):
    t = 0
    k = 1
    while type(pieces) is tuple:
        exits = pieces[0][1][0]
        sides = pieces[0][1][1]
        side = sides[1] if which else sides[0]
        while type(exits) is tuple:
            n = exits[0][0]
            t = ways_out(exits[0][1], get(n, wants), get(n, starts), pieces[0][0], get(k, starts), side, end, t)
            side = 0
            exits = exits[1]
        k = k + 1
        pieces = pieces[1]
    return t


def sure_ways(l, bad):
    while type(l) is tuple:
        if l[0] == 0:
            return 0
        if l[0] != 1:
            if get(l[0] - 1, bad):
                return 0
        l = l[1]
    return 1


def bad_places(n, ways, bad):
    again = 1
    while again:
        again = 0
        i = 1
        while i < n:
            if get(i, bad) == 0:
                if sure_ways(get(i, ways), bad) == 0:
                    bad = put(i, 1, bad)
                    again = 1
            i = i + 1
    return bad


# places without a way, and those of the first piece, are not known
def start_bad(n, from_, to, ways):
    bad = 0
    i = 1
    while i < n:
        if get(i, ways) == 0 or from_ <= i and i < to:
            bad = put(i, 1, bad)
        i = i + 1
    return bad


def good_inputs(inputs, i, bad):
    if type(inputs) is tuple:
        rest = good_inputs(inputs[1], i + 1, bad)
        return rest if get(i, bad) else (inputs[0], rest)
    return 0


def good_all(pieces, i, bad):
    if type(pieces) is tuple:
        return (good_inputs(pieces[0][0], i, bad), good_all(pieces[1], i + size(pieces[0][0]), bad))
    return 0


def one_end(pieces, first, end, which):
    wants = inputs_of(pieces)
    starts = offsets(pieces)
    n = 1 + size_all(pieces)
    ways = all_ways(pieces, wants, starts, end, which)
    from_ = get(first, starts)
    return good_all(pieces, 1, bad_places(n, ways, start_bad(n, from_, from_ + size(get(first, wants)), ways)))


def size_all(pieces):
    n = 0
    while type(pieces) is tuple:
        n = n + size(pieces[0][0])
        pieces = pieces[1]
    return n


# How many numbers of this many bits are below 0. The least of them is that many below, and the greatest one less above: two's complement, as in
# lib/machine/word.chyp, where this is word.half. The size of a register is not written in this file: it is an input, `bits`
def half(bits):
    return 1 << (bits - 1)


# For each piece, the inputs that are less than some number, and those that are greater than one, on every way to the piece. Those are not
# the greatest or the least number that fits. A piece is (inputs, (exits, (value, value))): on its first way out, a test has shown that
# the first of these two is less than something, and the second greater
@backed(FILE, 'holding.limits', AS_IS)
def limits(pieces, first, bits):
    top = half(bits)
    return (one_end(pieces, first, top - 1, 0), one_end(pieces, first, 0 - top, 1))


# ---------- the least and the greatest number that an instruction may give, or 0 if that can be any. Instructions are 1 and, 2 or, 3 xor,
# 4 add, 5 subtract, 6 the rest of a division (of the first by the second), 7 multiply, and 8, 16 and 32 for the lower bits of a number with their sign
def least_top(given):
    top = 0
    while type(given) is tuple:
        r = given[0]
        if type(r) is tuple:
            if 0 <= r[0]:
                if top == 0:
                    top = r[1] + 1
                elif r[1] < top:
                    top = r[1] + 1
        given = given[1]
    return (0, top - 1) if top else 0


# all bits up to the highest one of this number
def filled(n):
    p = 1
    while p <= n:
        p = p * 2
    return p - 1


def that_fit(low, high, bits):
    if low < 0 - half(bits) or half(bits) <= high:
        return 0
    return (low, high)


@backed(FILE, 'holding.span', AS_IS)
def span(box, given, bits):
    if 7 < box:
        top = half(box)
        return (0 - top, top - 1)
    if box == 1:
        return least_top(given)
    if size(given) != 2:
        return 0
    x = given[0]
    y = given[1][0]
    if type(y) is int:
        return 0
    if box == 6:
        return (0, y[1] - 1) if 0 < y[0] else 0
    if type(x) is int:
        return 0
    if box == 4:
        return that_fit(x[0] + y[0], x[1] + y[1], bits)
    if box == 5:
        return that_fit(y[0] - x[1], y[1] - x[0], bits)
    if box == 2 or box == 3:
        if x[0] < 0 or y[0] < 0:
            return 0
        return (0, filled(y[1] if x[1] < y[1] else x[1]))
    return 0


# Whether a sum (4), a difference (5) or a product (7) of numbers in these ranges, source first, never fits in this many bits. Each `1` or `below`
# here is a theorem of lib/machine/word.chyp, for any number of bits: sum_high, sum_low, sub_high, sub_low, mul_high, mul_high_neg and mul_low
@backed(FILE, 'holding.never', AS_IS)
def never(box, x, y, bits):
    if type(x) is int or type(y) is int:
        return 0
    if box == 4:
        return below(x[1] + y[1], bits) if x[0] + y[0] < half(bits) else 1
    if box == 5:
        return below(y[1] - x[0], bits) if y[0] - x[1] < half(bits) else 1
    if box == 7:
        if 0 <= x[0]:
            if 0 <= y[0]:
                return 0 if x[0] * y[0] < half(bits) else 1
            return below(x[0] * y[1], bits) if y[1] <= 0 else 0
        if x[1] <= 0:
            if 0 <= y[0]:
                return below(x[1] * y[0], bits)
            if y[1] <= 0:
                return 0 if x[1] * y[1] < half(bits) else 1
    return 0


def below(high, bits):
    return 1 if high < 0 - half(bits) else 0


# the step that makes this value: (what it makes, (which instruction, what it works on)), or 0
def maker(v, steps):
    while type(steps) is tuple:
        if has(v, steps[0][0]):
            return steps[0]
        steps = steps[1]
    return 0


def span_of(o, steps, deep, bits):
    if o[0] == 'n':
        return (o[1], o[1])
    if deep == 0:
        return 0
    m = maker(o[1], steps)
    if m == 0:
        return 0
    if m[1][0] == 0:
        return 0
    return span(m[1][0], spans_of(m[1][1], steps, deep - 1, 2, bits), bits)


def spans_of(l, steps, deep, many, bits):
    if type(l) is tuple:
        if many:
            return (span_of(l[0], steps, deep, bits), spans_of(l[1], steps, deep, many - 1, bits))
    return 0


# Whether this instruction in this piece can't give a number that is too big. `less` and `more` are what `limits` says about the piece
@backed(FILE, 'holding.fits', AS_IS)
def fits(box, source, to, steps, less, more, bits):
    if box != 4 and box != 5:
        return 0
    if span(box, (span_of(source, steps, 4, bits), (span_of(to, steps, 4, bits), 0)), bits):
        return 1
    one = ('n', 1)
    if source == one:
        if to[0] == 'v':
            return has(to[1], less if box == 4 else more)
    if box == 4:
        if to == one:
            if source[0] == 'v':
                return has(source[1], less)
    return 0


# The same for an instruction in a piece
@backed(FILE, 'holding.too_big', AS_IS)
def too_big(box, source, to, steps, bits):
    return never(box, span_of(source, steps, 4, bits), span_of(to, steps, 4, bits), bits)


# ---------- who frees what: `held` has (value, (1 if this piece has to free it, the last step that needs it))
def found(v, held):
    while type(held) is tuple:
        if held[0][0] == v:
            return held[0]
        held = held[1]
    return 0


# (for each value that is handed on at this step, 1 if it has to be kept first, those that are given away). Those in `stay` are not
def handing(step, held, way, stay, gone):
    if type(way) is tuple:
        h = found(way[0], held)
        if type(h) is tuple:
            if h[1] == (1, step):
                if has(way[0], gone) == 0:
                    if has(way[0], stay) == 0:
                        r = handing(step, held, way[1], stay, (way[0], gone))
                        return ((0, r[0]), r[1])
            r = handing(step, held, way[1], stay, gone)
            return ((1, r[0]), r[1])
        r = handing(step, held, way[1], stay, gone)
        return ((0, r[0]), r[1])
    return (0, gone)


# what is dropped after this step
def drops(step, held, gone):
    if type(held) is tuple:
        rest = drops(step, held[1], gone)
        if held[0][1] == (1, step):
            if has(held[0][0], gone) == 0:
                return (held[0][0], rest)
        return rest
    return 0


# ---------- pairs. In these tables a step is 1 more than it is, or 2 more where a value is born, so that 0 is for none
def last_uses(steps, ways, tested):
    t = 0
    i = 1
    while type(steps) is tuple:
        t = numbered(steps[0][1][0], i, t)
        i = i + 1
        steps = steps[1]
    while type(ways) is tuple:
        t = numbered(words(ways[0]), i, t)
        ways = ways[1]
    return numbered(tested, i, t)


def words(way):
    if type(way) is tuple:
        if way[0][1][0] == 'v':
            return (way[0][1][1], words(way[1]))
        return words(way[1])
    return 0


def births(inputs, steps):
    t = numbered(inputs, 1, 0)
    i = 2
    while type(steps) is tuple:
        t = numbered(steps[0][0], i, t)
        i = i + 1
        steps = steps[1]
    return t


# the first step that hands this on, or the end, or -1
def handed_at(v, steps, ways):
    i = 0
    while type(steps) is tuple:
        if has(v, words(steps[0][1][1])):
            return i
        i = i + 1
        steps = steps[1]
    while type(ways) is tuple:
        if has(v, words(ways[0])):
            return i
        ways = ways[1]
    return 0 - 1


# what a value was found in is needed as long as that value
def outlast(last, pairs, apart):
    again = 1
    while again:
        again = 0
        todo = pairs
        while type(todo) is tuple:
            v = todo[0][0]
            if has(v, apart) == 0:
                wholes = todo[0][1][1][0]
                while type(wholes) is tuple:
                    if get(wholes[0], last) < get(v, last):
                        last = put(wholes[0], get(v, last), last)
                        again = 1
                    wholes = wholes[1]
            todo = todo[1]
    return last


# the value that is this part of the pair v, if it is handed on
def part_of(v, which, pairs, last, steps, ways):
    r = 0
    while type(pairs) is tuple:
        c = pairs[0][1]
        if c[1][1][1] == which:
            if c[0] != ('n', 0):
                if has(v, c[1][0]):
                    if get(pairs[0][0], last):
                        if 0 <= handed_at(pairs[0][0], steps, ways):
                            r = pairs[0][0]
        pairs = pairs[1]
    return r


def opened_now(v, first, second, pairs):
    if type(pairs) is tuple:
        n = pairs[0][0]
        c = pairs[0][1]
        rest = opened_now(v, first, second, pairs[1])
        if n == v:
            return ((n, (c[0], (c[1][0], (0, c[1][1][1])))), rest)
        if n == first or n == second:
            return ((n, (c[0], (0, (1, c[1][1][1])))), rest)
        return (pairs[0], rest)
    return 0


def sooner(first, second, steps, ways):
    if first == 0:
        return handed_at(second, steps, ways)
    if second == 0:
        return handed_at(first, steps, ways)
    a = handed_at(first, steps, ways)
    b = handed_at(second, steps, ways)
    return a if a < b else b


# Where a pair ends and its parts are handed on, they can move out of it. s is (pairs, what is opened: (step, (which parts, value)))
def open_pair(v, steps, ways, tested, last, s):
    first = part_of(v, 1, s[0], last, steps, ways)
    second = part_of(v, 2, s[0], last, steps, ways)
    if first == 0:
        if second == 0:
            return s
    at = get(v, outlast(last_uses(steps, ways, tested), s[0], (first, (second, 0)))) - 1
    if at < sooner(first, second, steps, ways):
        which = (1 if first else 0) + (2 if second else 0)
        return (opened_now(v, first, second, s[0]), ((at, (which, v)), s[1]))
    return s


def open_pairs(todo, born, steps, ways, tested, last, s):
    while type(todo) is tuple:
        c = todo[0][1]
        if c[1][1][0]:
            if c[0] == ('n', 1):
                if get(todo[0][0], born):
                    if handed_at(todo[0][0], steps, ways) < 0:
                        s = open_pair(todo[0][0], steps, ways, tested, last, s)
        todo = todo[1]
    return s


def owners(pairs, born, last):
    if type(pairs) is tuple:
        v = pairs[0][0]
        b = get(v, born)
        until = get(v, last) - 1
        if until < 0:
            until = b - 2 if b else 0 - 1
        return ((v, (1 if pairs[0][1][1][1][0] and b else 0, until)), owners(pairs[1], born, last))
    return 0


# a number is no pair, and nothing is to be done for it
def do(what, kind, word, rest):
    if kind[0] == 'n':
        if kind[1] != 1:
            return rest
    return ((what, (kind, word)), rest)


def keep_first(kept, way, rest):
    if type(way) is tuple:
        more = keep_first(kept[1], way[1], rest)
        return do('keep', way[0][0], way[0][1], more) if kept[0] else more
    return rest


def drop_all(l, pairs, rest):
    if type(l) is tuple:
        h = found(l[0], pairs)
        return do('drop', h[1][0], ('v', l[0]), drop_all(l[1], pairs, rest))
    return rest


def operands_of(way):
    if type(way) is tuple:
        return (way[0][1][1] if way[0][1][0] == 'v' else 0, operands_of(way[1]))
    return 0


def opened_at(i, opened, rest):
    while type(opened) is tuple:
        if opened[0][0] == i:
            rest = (('open', opened[0][1]), rest)
        opened = opened[1]
    return rest


def with_calls(steps, i, held, pairs, opened):
    if type(steps) is tuple:
        way = steps[0][1][1]
        r = handing(i, held, operands_of(way), 0, 0)
        rest = with_calls(steps[1], i + 1, held, pairs, opened)
        rest = opened_at(i, opened, drop_all(drops(i, held, r[1]), pairs, rest))
        return keep_first(r[0], way, (('step', i), rest))
    return 0


def at_the_end(ways, i, held, pairs):
    if type(ways) is tuple:
        r = handing(i, held, operands_of(ways[0]), 0, 0)
        return (keep_first(r[0], ways[0], drop_all(drops(i, held, r[1]), pairs, 0)), at_the_end(ways[1], i, held, pairs))
    return 0


# When a piece keeps and drops pairs. Whoever gets a pair has to drop it, or hand it on. A pair that was found in another one belongs to
# that one, so it is kept before it is handed on. A step is (what it makes, (the values that it uses, the pairs that it hands on)), and a
# pair that is handed on is (its kind, its word). `ways` has those that are handed on at each end. `pairs` has (value, (kind, (the values
# that it was found in, (1 if this piece has to free it, 1 or 2 if it is the first or second part)))).
# Gives what to do, in order: ('step', number), ('keep', (kind, word)), ('drop', (kind, word)), ('open', (1, 2 or 3 for both parts, value)).
# And the same for each end
@backed(FILE, 'holding.settled', AS_IS)
def settled(inputs, steps, ways, tested, pairs):
    born = births(inputs, steps)
    last = last_uses(steps, ways, tested)
    s = open_pairs(pairs, born, steps, ways, tested, last, (pairs, 0))
    held = owners(s[0], born, outlast(last, s[0], 0))
    before = drop_all(drops(0 - 1, held, 0), s[0], with_calls(steps, 0, held, s[0], s[1]))
    return (before, at_the_end(ways, size(steps), held, s[0]))


# ---------- rows of numbers
def join(a, b):
    while type(a) is tuple:
        if has(a[0], b) == 0:
            b = (a[0], b)
        a = a[1]
    return b


def in_rows(l, base):
    r = 0
    while type(l) is tuple:
        r = join(get(l[0], base), r)
        l = l[1]
    return r


def found_in(outs, old, rows, base):
    while type(outs) is tuple:
        base = put(outs[0], join((outs[0], 0), old) if has(outs[0], rows) else old, base)
        outs = outs[1]
    return base


# for each value, the rows of this piece that it may be a place in
def origins(steps, base):
    while type(steps) is tuple:
        b = steps[0][1]
        base = found_in(steps[0][0], 0 if b[1][0] else in_rows(b[0], base), b[1][1][1], base)
        steps = steps[1]
    return base


def own_bases(rows):
    t = 0
    while type(rows) is tuple:
        t = put(rows[0], (rows[0], 0), t)
        rows = rows[1]
    return t


# (rows, the last step that needs each, and the step that makes it)
def row_uses(steps, ends, base):
    t = 0
    i = 1
    while type(steps) is tuple:
        t = numbered(in_rows(steps[0][1][0], base), i, t)
        i = i + 1
        steps = steps[1]
    return numbered(in_rows(ends, base), i, t)


def made_rows(steps, rows):
    while type(steps) is tuple:
        rows = join(steps[0][1][1][1][1], rows)
        steps = steps[1]
    return rows


def row_births(steps):
    t = 0
    i = 2
    while type(steps) is tuple:
        t = numbered(steps[0][1][1][1][1], i, t)
        i = i + 1
        steps = steps[1]
    return t


def insert(x, l):
    if type(l) is tuple:
        if l[0] < x:
            return (l[0], insert(x, l[1]))
    return (x, l)


def in_order(l):
    r = 0
    while type(l) is tuple:
        r = insert(l[0], r)
        l = l[1]
    return r


def without(l, gone):
    if type(l) is tuple:
        if has(l[0], gone):
            return without(l[1], gone)
        return (l[0], without(l[1], gone))
    return 0


def row_owners(l, mine, last, born):
    if type(l) is tuple:
        until = get(l[0], last) - 1
        if until < 0:
            until = get(l[0], born) - 2 if get(l[0], born) else 0 - 1
        return ((l[0], (has(l[0], mine), until)), row_owners(l[1], mine, last, born))
    return 0


# is a place in this row handed on too, or used, as another value?
def used_inside(v, uses, base):
    while type(uses) is tuple:
        if uses[0] != v:
            if has(v, get(uses[0], base)):
                return 1
        uses = uses[1]
    return 0


def staying(way, uses, base):
    if type(way) is tuple:
        rest = staying(way[1], uses, base)
        return (way[0], rest) if used_inside(way[0], uses, base) else rest
    return 0


def drop_rows(l, rest):
    if type(l) is tuple:
        return (('drop', l[0]), drop_rows(l[1], rest))
    return rest


def keep_rows(kept, way, rest):
    if type(way) is tuple:
        more = keep_rows(kept[1], way[1], rest)
        return (('keep', way[0]), more) if kept[0] else more
    return rest


def how_many(v, l):
    n = 0
    while type(l) is tuple:
        if l[0] == v:
            n = n + 1
        l = l[1]
    return n


def most(v, ways):
    n = 0
    while type(ways) is tuple:
        k = how_many(v, ways[0])
        n = k if n < k else n
        ways = ways[1]
    return n


def keep_times(v, n, rest):
    while 0 < n:
        rest = (('keep', v), rest)
        n = n - 1
    return rest


def rows_at_the_end(l, ways, mine):
    if type(l) is tuple:
        return keep_times(l[0], most(l[0], ways) - has(l[0], mine), rows_at_the_end(l[1], ways, mine))
    return 0


def all_ways_rows(ways):
    r = 0
    while type(ways) is tuple:
        r = join(ways[0], r)
        ways = ways[1]
    return r


def rows_with_calls(steps, i, held, base, mine, ways):
    if type(steps) is tuple:
        b = steps[0][1]
        way = in_order(b[1][1][0])
        r = handing(i, held, way, staying(way, b[0], base), 0)
        rest = rows_with_calls(steps[1], i + 1, held, base, without(mine, r[1]), ways)
        return keep_rows(r[0], way, (('step', i), drop_rows(drops(i, held, r[1]), rest)))
    return rows_at_the_end(in_order(all_ways_rows(ways)), ways, mine)


# When a piece keeps and drops rows of numbers. `rows` are those among its inputs. A step is (what it makes, (the values that it uses,
# (1 if what it makes is nothing found in a row, (the rows that it hands on, the rows that it makes))))). `ways` has the rows that are
# handed on at each end, and `ends` the values that are used there. Gives ('step', number), ('keep', row) and ('drop', row)
@backed(FILE, 'holding.rows_settled', AS_IS)
def rows_settled(inputs, rows, steps, ways, ends):
    mine = made_rows(steps, rows)
    base = origins(steps, own_bases(rows))
    last = row_uses(steps, ends, base)
    born = row_births(steps)
    before = drops(0 - 1, row_owners(onto_end(inputs, in_order(without(mine, inputs))), mine, last, born), 0)
    held = row_owners(in_order(join(inputs, mine)), mine, last, born)
    return drop_rows(before, rows_with_calls(steps, 0, held, base, mine, ways))


def onto_end(a, b):
    if type(a) is tuple:
        return (a[0], onto_end(a[1], b))
    return b
