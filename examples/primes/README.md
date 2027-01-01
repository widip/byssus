# Which prime test?

A program that looks at the form of a number and picks the cheapest test that a known theorem covers. Where no theorem covers it, it says `unknown`: it never guesses.

    $ byssus run examples/primes/prime.chyp tell n.2147483647
    s.lucas_lehmer * s.prime ; cons
    $ byssus run examples/primes/prime.chyp tell n.3221225473
    s.proth * s.prime ; cons

| Rule | For | What it can say | Theorem |
|---|---|---|---|
| trying divisors | any n, picked for small and for even ones | prime, not prime | none: it is the definition here |
| Lucas-Lehmer | 2^p - 1, p > 2 | prime, not prime | `granted_lucas_lehmer.chyp` |
| Proth | k 2^e + 1 with 2^e above k | prime | `granted_pocklington.chyp`, with 2 as the only factor |
| strong tests to the first 1 to 13 prime bases | odd n above 41 and below 3317044064679887385961981 | prime, not prime | `granted_strong_bases.chyp` |
| Pocklington | larger n, if the prime factors of n - 1 below 1,000 multiply to the root of n or more | prime | `granted_pocklington.chyp` |
| Fermat | goes with the two rules that only say "prime", and alone for the other large n | not prime | `granted_fermat.chyp` |

## What is proved

`prime_proof.chyp`, `prime_by`: for **any** choice c, `prime.by(c, n) = is.prime(n)`, where `is.prime` tries all divisors. So nobody has to trust the program that chooses. Each rule asks for its own
conditions before it answers, and a bad choice only costs time. Chyp accepts the 274 steps. They rest on the four granted theorems, each in a file with its conditions, its source and what
was read of it, and on byssus's own laws.

Not proved: that the choice is the cheapest. It compares estimates, `cost.trying` and the others in `prime.chyp`: how many multiplications and divisions a rule needs at most.

## Limits

- `prime` tries divisors where no rule settles n, which may take for ever. `tell` and `prime.or.unknown` don't. 10^30 + 57 is unknown.
- The bounds of the strong tests come from long computations of other people, in the papers that the file names. Nobody has checked them formally.
- `rest`, `strong`, `lucas.passes` and `pocklington` work out what the theorems speak of. That they agree with the textbook is tested (`tests/test_prime_choice.py`), not proved.
- Elliptic curve certificates, for large numbers without a special form, are not here.
- Large numbers need `byssus run`, which has no limit on size. A compiled program has 64 bits, so the squares have to fit in them.
