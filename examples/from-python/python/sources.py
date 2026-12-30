# Made by make.py from helpers.py and run.py: what a translated program may need, as texts
def source_num():
    return letters('\n\ndef num(a):\n    return a if type(a) is int else 0\n')


def source_first():
    return letters('\n\ndef first(a):\n    return a[0] if type(a) is tuple else 0\n')


def source_second():
    return letters('\n\ndef second(a):\n    return a[1] if type(a) is tuple else 0\n')


def source_div():
    return letters('\n\ndef div(a, b):\n    return a // b if b else 0\n')


def source_mod():
    return letters('\n\ndef mod(a, b):\n    return a % b if b else 0\n')


def source_shl():
    return letters('\n\ndef shl(a, b):\n    return a << b if 0 <= b and b <= 65536 else 0\n')


def source_shr():
    return letters('\n\ndef shr(a, b):\n    return a >> b if b > 0 else a\n')


def source_wrap():
    return letters('\n\ndef wrap(n, a):\n    if n <= 0 or n > 65536:\n        return 0\n    half = 1 << n - 1\n    return (a + half) % (2 * half) - half\n')


def source_assoc():
    return letters('\n\ndef assoc(key, table):\n    while type(table) is tuple:\n        if type(table[0]) is tuple and table[0][0] == key:\n            return table[0][1]\n        table = table[1]\n    return 0\n')


def source_run():
    out = letters('\n\ndef needs_block(b, need):\n    need = needs_shape(second(b), need)\n    b = first(b)\n    while type(b) is tuple:\n        k, r = b[0]\n        need = needs(r, need) if assoc(k, need) else need\n        b = b[1]\n    return need\n')
    out = join(letters('\n\ndef needs(r, need):\n    t, a = r\n    if t == \'if\':\n        b = second(a)\n        need = needs_shape(first(a), need)\n        need = needs_block(first(b), need)\n        return needs_block(first(second(b)), need)\n    return needs_shape(second(a), need)\n'), out)
    out = join(letters('\n\ndef needs_shape(s, need):\n    while first(s) == \'P\':\n        need = needs_shape(first(second(s)), need)\n        s = second(second(s))\n    return ((s[1], 1), need) if first(s) == \'D\' else need\n'), out)
    out = join(letters('\n\ndef line(functions, t, a, known):\n    if t == \'op\':\n        return operate(first(a), shape(second(a), known))\n    if t == \'call\':\n        return enter(functions, assoc(first(a), functions), shape(second(a), known))\n    b = second(a)\n    return block(functions, first(b) if shape(first(a), known) else first(second(b)), known)\n'), out)
    out = join(letters('\n\ndef lines(functions, b, known, need):\n    if type(b) is not tuple:\n        return known\n    k, r = b[0]\n    if not assoc(k, need):\n        return lines(functions, b[1], known, need)\n    known = lines(functions, b[1], known, needs(r, need))\n    return ((k, line(functions, first(r), second(r), known)), known)\n'), out)
    out = join(letters('\n\ndef block(functions, b, known):\n    return shape(second(b), lines(functions, first(b), known, needs_shape(second(b), 0)))\n'), out)
    out = join(letters('\n\ndef shape(s, known):\n    t = first(s)\n    if t == \'S\':\n        return s[1]\n    if t == \'D\':\n        return assoc(s[1], known)\n    return (shape(first(second(s)), known), shape(second(second(s)), known)) if t == \'P\' else 0\n'), out)
    out = join(letters('\n\ndef fill(s, x, known):\n    while first(s) == \'P\':\n        known = fill(first(second(s)), first(x), known)\n        s = second(second(s))\n        x = second(x)\n    return ((s[1], x), known) if first(s) == \'D\' else known\n'), out)
    out = join(letters('\n\ndef enter(functions, f, x):\n    return block(functions, second(f), fill(first(f), x, 0))\n'), out)
    out = join(letters('\n\ndef run(p, x):\n    while type(p) is tuple:\n        t, a = p\n        if t == \'id\':\n            return x\n        if t == \'const\':\n            return a\n        if t == \'op\':\n            return operate(a, x)\n        if type(a) is not tuple:\n            return 0\n        if t == \'rec\':\n            return enter(a[0], a[1], x)\n        if t == \'seq\':\n            x = run(a[0], x)\n            p = a[1]\n        elif t == \'fork\':\n            return (run(a[0], x), run(a[1], x))\n        elif t == \'if\' and type(a[1]) is tuple:\n            p = a[1][0] if run(a[0], x) else a[1][1]\n        else:\n            return 0\n    return 0\n'), out)
    out = join(letters('\n\ndef operate(o, v):\n    a = first(v)\n    b = second(v)\n    if o == \'fst\':\n        return a\n    if o == \'snd\':\n        return b\n    if o == \'pairp\':\n        return 1 if type(v) is tuple else 0\n    if o == \'dyn\':\n        return v\n    if o == \'eq\':\n        return 1 if a == b else 0\n    if o == \'ite\':\n        return first(b) if a else second(b)\n    if o == \'run\':\n        return run(a, b)\n    if o == \'pev\':\n        return (\'seq\', ((\'fork\', ((\'const\', b), (\'id\', 0))), a))\n    if o == \'comp\':\n        return (\'seq\', (a, b))\n    if o == \'assoc\':\n        return assoc(a, b)\n    a = num(a)\n    b = num(b)\n    if o == \'lt\':\n        return 1 if a < b else 0\n    if o == \'add\':\n        return a + b\n    if o == \'sub\':\n        return a - b\n    if o == \'mul\':\n        return a * b\n    if o == \'div\':\n        return div(a, b)\n    if o == \'mod\':\n        return mod(a, b)\n    if o == \'band\':\n        return a & b\n    if o == \'bor\':\n        return a | b\n    if o == \'bxor\':\n        return a ^ b\n    if o == \'shl\':\n        return shl(a, b)\n    if o == \'shr\':\n        return shr(a, b)\n    if o == \'wrap\':\n        return wrap(a, b)\n    return 0\n'), out)
    out = join(letters('\n\ndef assoc(key, table):\n    while type(table) is tuple:\n        if type(table[0]) is tuple and table[0][0] == key:\n            return table[0][1]\n        table = table[1]\n    return 0\n'), out)
    return out
