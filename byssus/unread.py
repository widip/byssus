"""Leaves out of a specialized program what nobody reads: inputs of its functions, and parts of inputs and results.

A program that smix made is a value, (rec . (definitions . entry)). For each variable this works out how much of its value is
read later, on any path: nothing (0), all of it (1), or a pair of the two for its halves. Reading is what an operation does. Passing on
a value reads what the other function reads. The least such answer is found by starting with nothing read, and going round until nothing
is new. Then each input that is read in part becomes one input for each part that is read, and what nobody reads of a result becomes 0.

This keeps the answers: `fst` and `snd` have an answer for any value. A call whose result nobody reads stays, unless its function is known
to end (`ends`), since a program that never ends has no answer.

prelude/compiler/unread.chyp is made from the functions between the two lines, by a translator that isn't published. So they only
use what the translator from Python to Chyp knows: whole numbers, pairs, words, `if` and functions. A table is a dict that `put` changes, so an
older form of it is never used again.
"""
from __future__ import annotations

from typing import Any

from .backed import backed

FILE = 'prelude/compiler/unread.chyp'


def get(key: int, table: Any) -> Any:
    """table.get of prelude/compiler/table.chyp. Here a table is a dict, or 0 when it is empty."""
    return table.get(key, 0) if table else 0


def put(key: int, value: Any, table: Any) -> Any:
    table = table or {}
    table[key] = value
    return table


# ------------------------------------------------------------ from here on also in Chyp
def join(a, b):
    if a == b:
        return a
    if b == 0:
        return a
    if a == 0:
        return b
    if type(a) is tuple:
        if type(b) is tuple:
            return (join(a[0], b[0]), join(a[1], b[1]))
    return 1


def deep(a):
    if type(a) is tuple:
        x = deep(a[0])
        y = deep(a[1])
        return 1 + (x if y < x else y)
    return 0


def trimmed(a):
    if type(a) is tuple:
        x = trimmed(a[0])
        y = trimmed(a[1])
        if x == 1:
            if y == 1:
                return 1
        return (x, y)
    return a


def read(k, how, m):
    old = get(k, m[0])
    now = join(old, how)
    if now == old:
        return m
    if 64 < deep(now):
        now = 1
    return (put(k, now, m[0]), (m[1][0], 1))


def read_shape(s, how, m):
    if how == 0:
        return m
    if s[0] == 'D':
        return read(s[1], how, m)
    if s[0] == 'P':
        if type(how) is tuple:
            return read_shape(s[1][1], how[1], read_shape(s[1][0], how[0], m))
        return read_shape(s[1][1], 1, read_shape(s[1][0], 1, m))
    return m


def asked(params, reads):
    if params[0] == 'P':
        a = asked(params[1][0], reads)
        b = asked(params[1][1], reads)
        if a == 0:
            if b == 0:
                return 0
        return (a, b)
    if params[0] == 'D':
        return get(params[1], reads)
    return 0


# has a step to run although nobody uses its result? `ends` has the numbers of the functions that are known to end
def stays(rhs, ends):
    if rhs[0] == 'if':
        if stay(rhs[1][1][0][0], ends):
            return 1
        return stay(rhs[1][1][1][0][0], ends)
    if rhs[0] == 'call':
        if type(rhs[1][0]) is tuple:             # (name, number). A program that something else made may have other names
            return 0 if get(rhs[1][0][1], ends) else 1
        return 1
    if rhs[1][0] == 'run':
        return 1
    return 1 if rhs[1][0] == 'stop' else 0


def stay(binds, ends):
    if type(binds) is tuple:
        if stays(binds[0][1], ends):
            return 1
        return stay(binds[1], ends)
    return 0


def read_block(blk, how, defs, ends, m):
    return read_steps(blk[0], defs, ends, read_shape(blk[1], how, m))


def read_steps(binds, defs, ends, m):
    if type(binds) is tuple:
        how = get(binds[0][0], m[0])
        if how == 0:
            if stays(binds[0][1], ends) == 0:
                return read_steps(binds[1], defs, ends, m)
        return read_steps(binds[1], defs, ends, read_step(binds[0][1], how, defs, ends, m))
    return m


def read_step(rhs, how, defs, ends, m):
    arg = rhs[1]
    if rhs[0] == 'if':
        m = read_block(arg[1][0], how, defs, ends, read_shape(arg[0], 1, m))
        return read_block(arg[1][1][0], how, defs, ends, m)
    if rhs[0] == 'call':
        n = arg[0][1]
        old = get(n, m[1][0])
        now = (1, join(old[1] if old else 0, how))
        if now != old:
            m = (m[0], (put(n, now, m[1][0]), 1))
        return read_shape(arg[1], asked(get(n, defs)[0], m[0]), m)
    if arg[0] == 'dyn':
        return read_shape(arg[1], how, m)
    if arg[0] == 'fst':
        return read_shape(arg[1], (how, 0), m)
    if arg[0] == 'snd':
        return read_shape(arg[1], (0, how), m)
    return read_shape(arg[1], 1, m)


def read_defs(left, defs, ends, m):
    if type(left) is tuple:
        found = get(left[0][0][1], m[1][0])
        if found:
            m = read_block(left[0][1][1], found[1], defs, ends, m)
        return read_defs(left[1], defs, ends, m)
    return m


def read_all(program, defs, ends, m):
    if m[1][1]:
        m = read_block(program[1][1], 1, defs, ends, (m[0], (m[1][0], 0)))
        return read_all(program, defs, ends, read_defs(program[0], defs, ends, m))
    return m


def most_shape(s, n):
    if s[0] == 'P':
        return most_shape(s[1][1], most_shape(s[1][0], n))
    if s[0] == 'D':
        return s[1] if n < s[1] else n
    return n


def most(binds, n):
    if type(binds) is tuple:
        k = binds[0][0]
        rhs = binds[0][1]
        if n < k:
            n = k
        if rhs[0] == 'if':
            n = most(rhs[1][1][1][0][0], most(rhs[1][1][0][0], n))
        return most(binds[1], n)
    return n


def parts(how, n):
    if type(how) is tuple:
        a = parts(how[0], n)
        b = parts(how[1], a[1])
        return (('P', (a[0], b[0])), b[1])
    if how:
        return (('D', n), n + 1)
    return (('S', 0), n)


def split(params, reads, w):
    if params[0] == 'P':
        a = split(params[1][0], reads, w)
        b = split(params[1][1], reads, a[1])
        return (('P', (a[0], b[0])), b[1])
    if params[0] == 'S':
        return (params, w)
    how = trimmed(get(params[1], reads))
    made = (params, w[0]) if how == 1 else parts(how, w[0])
    return (made[0], (made[1], put(params[1], made[0], w[1])))


def shape(s, how, values):
    if how == 0:
        return ('S', 0)
    if s[0] == 'D':
        return get(s[1], values)
    if s[0] == 'P':
        if type(how) is tuple:
            return ('P', (shape(s[1][0], how[0], values), shape(s[1][1], how[1], values)))
        return ('P', (shape(s[1][0], 1, values), shape(s[1][1], 1, values)))
    return s


def half(s, second):
    if s[0] == 'P':
        return s[1][1] if second else s[1][0]
    if type(s[1]) is tuple:
        return ('S', s[1][1] if second else s[1][0])
    return ('S', 0)


def argument(params, s, o):
    if params[0] == 'P':
        a = part(params[1][0], s, 0, o)
        b = part(params[1][1], s, 1, a[1])
        return (('P', (a[0], b[0])), b[1])
    if params[0] == 'S':
        return (params, o)
    return (s, o)


def part(params, s, second, o):
    if params[0] == 'S':
        return (params, o)
    if s[0] == 'D':
        k = o[0]
        made = (k, ('op', ('snd' if second else 'fst', s)))
        return argument(params, ('D', k), (k + 1, (made, o[1])))
    return argument(params, half(s, second), o)


def turn(left, out):
    if type(left) is tuple:
        return turn(left[1], (left[0], out))
    return out


def write_block(blk, how, e, w):
    r = write_steps(turn(blk[0], 0), e, w, 0)
    return ((r[1], shape(blk[1], how, r[0][1])), r[0])


def write_steps(left, e, w, out):
    if type(left) is tuple:
        how = get(left[0][0], e[0])
        if how == 0:
            if stays(left[0][1], e[1][0]) == 0:
                return write_steps(left[1], e, w, out)
        r = write_step(left[0][0], left[0][1], how, e, w, out)
        return write_steps(left[1], e, r[0], r[1])
    return (w, out)


def write_step(k, rhs, how, e, w, out):
    arg = rhs[1]
    old = w[1]
    if rhs[0] == 'if':
        test = shape(arg[0], 1, old)
        yes = write_block(arg[1][0], how, e, w)
        no = write_block(arg[1][1][0], how, e, yes[1])
        made = ('if', (test, (yes[0], (no[0], ((('id', 0), ('id', 0)), ('S', 0))))))
        return ((no[1][0], put(k, ('D', k), no[1][1])), ((k, made), out))
    if rhs[0] == 'call':
        n = arg[0][1]
        s = shape(arg[1], asked(get(n, e[1][1][0])[0], e[0]), old)
        r = argument(get(n, e[1][1][1]), s, (w[0], out))
        return ((r[1][0], put(k, ('D', k), old)), ((k, ('call', (arg[0], r[0]))), r[1][1]))
    if arg[0] == 'dyn':
        return ((w[0], put(k, shape(arg[1], how, old), old)), out)
    if arg[0] == 'fst':
        return write_half(k, rhs, shape(arg[1], (how, 0), old), 0, w, out)
    if arg[0] == 'snd':
        return write_half(k, rhs, shape(arg[1], (0, how), old), 1, w, out)
    s = shape(arg[1], 1, old)
    return ((w[0], put(k, ('D', k), old)), ((k, ('op', (arg[0], s))), out))


def write_half(k, rhs, s, second, w, out):
    if s[0] == 'D':
        return ((w[0], put(k, ('D', k), w[1])), ((k, ('op', (rhs[1][0], s))), out))
    return ((w[0], put(k, half(s, second), w[1])), out)


def write_params(left, m, w, new):
    if type(left) is tuple:
        n = left[0][0][1]
        if get(n, m[1][0]):
            r = split(left[0][1][0], m[0], w)
            return write_params(left[1], m, r[1], put(n, r[0], new))
        return write_params(left[1], m, w, new)
    return (w, new)


def write_defs(left, results, e, w, out):
    if type(left) is tuple:
        n = left[0][0][1]
        found = get(n, results)
        if found:
            r = write_block(left[0][1][1], found[1], e, w)
            made = (left[0][0], (get(n, e[1][1][1]), r[0]))
            return write_defs(left[1], results, e, r[1], (made, out))
        return write_defs(left[1], results, e, w, out)
    return (w, turn(out, 0))


def same(s, values):
    if s[0] == 'P':
        return same(s[1][1], same(s[1][0], values))
    if s[0] == 'D':
        return put(s[1], s, values)
    return values


def index(left, table):
    if type(left) is tuple:
        return index(left[1], put(left[0][0][1], left[0][1], table))
    return table


def last(left, n):
    if type(left) is tuple:
        return last(left[1], most(left[0][1][1][0], most_shape(left[0][1][0], n)))
    return n


def mark(left, table):
    if type(left) is tuple:
        return mark(left[1], put(left[0], 1, table))
    return table


@backed(FILE, 'unread.without')
def without(program, ended):
    ends = mark(ended, 0)
    defs = index(program[0], 0)
    entry = program[1]
    m = read_all(program, defs, ends, (0, (0, 1)))
    n = 1 + last(program[0], most(entry[1][0], most_shape(entry[0], 0)))
    p = write_params(program[0], m, (n, same(entry[0], 0)), 0)
    e = (m[0], (ends, (defs, p[1])))
    r = write_defs(program[0], m[1][0], e, p[0], 0)
    return (r[1], (entry[0], write_block(entry[1], 1, e, r[0])[0]))


# ------------------------------------------------------------ up to here


def without_unread(prog: Any, ends: Any = 0) -> Any:
    """The same program, a value as smix makes it, without the inputs and parts that nobody reads. `ends` is a table with 1 for the number
    of each function that is known to end."""
    listed: Any = 0
    for n in sorted(ends or (), reverse=True):
        listed = (n, listed)
    return (prog[0], without(prog[1], listed))
