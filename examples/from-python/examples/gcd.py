# the greatest number that divides both
def gcd(a, b):
    while b:
        a, b = (b, a % b)
    return a
