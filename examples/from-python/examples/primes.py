def divides(d, n):
    return 1 if n % d == 0 else 0


def is_prime(n):
    if n < 2:
        return 0
    d = 2
    while d * d <= n:
        if divides(d, n):
            return 0
        d += 1
    return 1


# the primes up to n, as a list: (2, (3, (5, 0)))
def primes(n):
    found = 0
    while n >= 2:
        if is_prime(n):
            found = (n, found)
        n -= 1
    return found
