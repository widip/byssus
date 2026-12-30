"""Chyp programs used as Python functions. Run: python linked.py

With BYSSUS_BACKEND=both, every call also runs the Python body and compares the answers."""
from byssus import chyp


@chyp('power.chyp')
def power(n: int, x: int) -> int:
    """x to the n."""
    return x * power(n - 1, x) if n > 0 else 1


@chyp('power.chyp', 'power', n=5)
def fifth(n: int, x: int) -> int:
    """x to the 5: power, specialized when this file is loaded."""
    return x**n


@chyp('power5.chyp')
def power5(x: int) -> int:
    """x to the 5: written by `byssus specialize`, proved in power5_proof.chyp."""
    return x**5


if __name__ == '__main__':
    print(power(5, 3), fifth(3), power5(3))
