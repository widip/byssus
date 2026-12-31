# Known theorems that are used here without a proof

`tools/granted.py` writes this list from the files. Each file says where the theorem is proved, and who read what.
A theorem with no proof of ours is open work. The groups say who has read the original source, a paper or a book. Where nobody has, the statement
comes from a formal proof elsewhere, or from another text: the line `Checked` of the file says which.

## The original source was read (4)

| File | Theorem | Rules | Kind | Our own proof | Formal proof elsewhere |
|---|---|---|---|---|---|
| [`division`](division.chyp) | division with remainder | 4 | proved | none | yes |
| [`invariant_weight`](invariant_weight.chyp) | the von Mangoldt weight is not changed by the von Mangoldt chain | 2 | proved | none | none named |
| [`mangoldt_sum`](mangoldt_sum.chyp) | the von Mangoldt function adds up to the logarithm | 1 | proved | none | yes |
| [`weight_size`](weight_size.chyp) | the von Mangoldt weight is close to 1/(n log n) | 3 | proved | none | none named |

## The original source was only read through a summary (8)

| File | Theorem | Rules | Kind | Our own proof | Formal proof elsewhere |
|---|---|---|---|---|---|
| [`elimination`](elimination.chyp) | variable elimination | 1 | proved | only of what terms/rounds takes from it (next_same), from ten other laws about substitutions: `known/` in the proofs download | none named |
| [`fewer_variables`](fewer_variables.chyp) | filling in a term for a variable uses the variable up | 2 | proved | yes: `unification/variables`, about 170 steps, in `known/` of the proofs download | yes |
| [`first_difference`](first_difference.chyp) | the first difference of two terms (Robinson's disagreement set) | 6 | proved | yes, of all six: `unification/first`, 450 steps, in `known/` of the proofs download | none named |
| [`gcd_lcm`](gcd_lcm.chyp) | the numbers with "divides" are a distributive lattice, and products respect it | 4 | proved | ours, from the laws of numbers/divisors, 272 steps: `known/` in the proofs download | yes |
| [`occurs_check`](occurs_check.chyp) | the occurs check | 1 | proved | yes: `unification/filling`, about 100 steps, in `known/` of the proofs download | yes |
| [`presburger`](presburger.chyp) | Presburger's theorem (the arithmetic of whole numbers with sums and order, without products) | 14 | proved | yes, of all of them, from three laws and those of adding and taking away: `unification/order`, 152 steps, in `known/` of the proofs download | none named |
| [`solved_form`](solved_form.chyp) | a solution goes through the equations that it solves | 1 | proved | yes: `unification/filling`, about 100 steps, in `known/` of the proofs download | yes |
| [`unification`](unification.chyp) | the unification theorem | 2 | proved | none | yes |

## Nobody has read the original source for this (12)

| File | Theorem | Rules | Kind | Our own proof | Formal proof elsewhere |
|---|---|---|---|---|---|
| [`bezout`](bezout.chyp) | Bezout's identity | 1 | proved | none | yes |
| [`composition`](composition.chyp) | composition of substitutions | 1 | proved | yes: `unification/substitutions`, about 300 steps, in `known/` of the proofs download | yes |
| [`enumeration`](enumeration.chyp) | the enumeration theorem (there is a universal program) | 1 | proved | none | yes |
| [`factorization`](factorization.chyp) | the fundamental theorem of arithmetic | 3 | proved | none | yes |
| [`lucas_lehmer`](lucas_lehmer.chyp) | the Lucas-Lehmer test, the half that says "is prime" | 2 | proved | none | yes |
| [`no_occurrence`](no_occurrence.chyp) | a variable that is not in a term | 2 | proved | yes: `unification/filling` and `unification/variables`, in `known/` of the proofs download | yes |
| [`rogers`](rogers.chyp) | Rogers's fixed-point theorem | 1 | proved | none | yes |
| [`smn`](smn.chyp) | the s-m-n theorem, for one parameter and one input | 3 | proved | none | yes |
| [`square_of_two`](square_of_two.chyp) | when 2 is a square modulo a prime (the second supplement to quadratic reciprocity) | 1 | proved | none | yes |
| [`star`](star.chyp) | three laws of star, from regular expressions and relations | 3 | proved | ours, from the axioms of relations/repeat, 795 steps: `known/` in the proofs download (turn_star, star_open, denesting) | yes |
| [`sum_of_divisors`](sum_of_divisors.chyp) | the sum of the divisors of a number | 5 | proved | none | yes |
| [`truth_tables`](truth_tables.chyp) | completeness of propositional logic (truth tables) | 77 | proved | yes, of all of them, in `known/` of the proofs download, by asking one condition after another | none named |

## No original source is named: it follows from another theorem (2)

| File | Theorem | Rules | Kind | Our own proof | Formal proof elsewhere |
|---|---|---|---|---|---|
| [`power_of_sum`](power_of_sum.chyp) | the power p of a sum, modulo a prime p | 1 | proved | none | yes |
| [`square_part`](square_part.chyp) | every number is a square times a number without square factors, in only one way | 3 | proved | none | yes |

26 files with 145 rules. 11 have a proof of ours, at least in part.
