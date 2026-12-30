def num(a):
    return a if type(a) is int else 0


def first(a):
    return a[0] if type(a) is tuple else 0


def second(a):
    return a[1] if type(a) is tuple else 0


def div(a, b):
    return a // b if b else 0


def mod(a, b):
    return a % b if b else 0


def shl(a, b):
    return a << b if 0 <= b and b <= 65536 else 0


def shr(a, b):
    return a >> b if b > 0 else a


def wrap(n, a):
    if n <= 0 or n > 65536:
        return 0
    half = 1 << n - 1
    return (a + half) % (2 * half) - half
