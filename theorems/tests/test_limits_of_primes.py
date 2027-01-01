"""primes/limits: what it says of 1/(1 + the sum of 1/p), on the real primes.

    PYTHONPATH=FOLDER_OF_CHYP python -m pytest tests/test_limits_of_primes.py"""
import math
import random

from test_limits import LIMITS, kinds, own, value


def test_primes():
    """1/(1 + the sum of 1/p). The places from which on the sum is at least 1, 2 and 3 are 1, 5 and 277"""
    random.seed(4); laws = own('primes/limits'); assert len(laws) >= 12
    sums, total = [0, 1.0], 1.0
    for n in range(2, 4000): total += 1 / n if all(n % d for d in range(2, math.isqrt(n) + 1)) else 0; sums.append(total)
    boxes = {**LIMITS, 'over_primes': lambda n: sums[n], 'reaching': lambda c: {1: 1, 2: 5, 3: 277}[c], 'over.sums': lambda: ('sums',), 'at': lambda f, n: 1 / sums[n],
             'miss': lambda f, l, z, n: max(1 / sums[n] - l, math.exp(z)) - math.exp(z)}
    for name in ('at_over_sums', 'sums_grow', 'sums_far', 'sums_exp', 'log_sums_far', 'inv_sums', 'inv_sums_small', 'dist_sums', 'sums_near'):
        for _ in range(100):
            env = {v: random.randint(1, 3) if name == 'sums_grow' and k == 'n' else random.randint(1, 900) if k == 'n' else random.uniform(-1, 1) * (-1 if 'z' in name else 1) for v, k in kinds(laws[name][1], kinds(laws[name][0], {})).items()}
            a, b = (value(s, env, boxes) for s in laws[name])
            assert math.isclose(a, b, rel_tol=1e-9, abs_tol=1e-9), (name, env)
