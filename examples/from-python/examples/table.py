# The rows of the table "what is missing for Python to Chyp": names used many times, if, early return, for, while,
# break, print anywhere, and names that the library of byssus has (failed, body, digits)
def digits(n):
    count = 1
    while n > 9:
        n = n // 10
        count += 1
    return count


def failed(n, most):
    for d in range(2, n):
        if d * d > n:
            break
        if n % d == 0:
            print(n, "is", d, "times", n // d)
            return 1
    return 1 if n > most else 0


def body(most):
    found = 0
    for n in range(2, most):
        if failed(n, most):
            pass
        else:
            found += 1
            print(n, "is a prime number", "with one digit" if digits(n) == 1 else "with more digits")
    return found


def main():
    print("hello from Python")
    print("found:", body(14))


main()
