# Known theorems that are used here without a proof

`tools/granted.py` writes this list from the files. Each file says where the theorem is proved, and who read what.
A theorem with no proof of ours is open work. The groups say who has read the original source, a paper or a book. Where nobody has, the statement
comes from a formal proof elsewhere, or from another text: the line `Checked` of the file says which.

## The original source was read (12)

| File | Theorem | Rules | Kind | Our own proof | Formal proof elsewhere |
|---|---|---|---|---|---|
| [`division`](division.chyp) | division with remainder | 2 | proved | none | yes |
| [`ending`](ending.chyp) | a typed lambda calculus with rules ends, if each rule calls its function only on something smaller (Blanqui, 2018, Theorem 1) | 1 | proved | none | none named |
| [`extension`](extension.chyp) | sign extension and zero extension keep the number | 2 | proved | none | yes |
| [`grh_classes`](grh_classes.chyp) | the number of primes in a class, if the generalized Riemann hypothesis holds (Ernvall-Hytonen and Palojarvi) | 2 | proved | none | none named |
| [`invariant_weight`](invariant_weight.chyp) | the von Mangoldt weight is not changed by the von Mangoldt chain | 2 | proved | none | none named |
| [`mangoldt_sum`](mangoldt_sum.chyp) | the von Mangoldt function adds up to the logarithm | 1 | proved | none | yes |
| [`platt_check`](platt_check.chyp) | Platt's check of the generalized Riemann hypothesis, for characters of small modulus and up to some height. This is a computation | 8 | proved | none | yes |
| [`prime_ladder`](prime_ladder.chyp) | a ladder of primes up to 10^27. This is a computation | 3 | proved | none | yes |
| [`primes_in_classes`](primes_in_classes.chyp) | explicit bounds for the primes in a class, for every modulus up to 1200 | 4 | proved | none | none named |
| [`remainder`](remainder.chyp) | division with remainder, for the numbers 1, 2, 3 ... | 2 | proved | none | yes |
| [`ternary_large`](ternary_large.chyp) | the ternary Goldbach conjecture for large numbers, given Platt's check (Vinogradov without a bound, Helfgott from 10^27) | 3 | proved | none | yes |
| [`weight_size`](weight_size.chyp) | the von Mangoldt weight is close to 1/(n log n) | 3 | proved | none | none named |

## The original source was only read through a summary (13)

| File | Theorem | Rules | Kind | Our own proof | Formal proof elsewhere |
|---|---|---|---|---|---|
| [`elimination`](elimination.chyp) | variable elimination | 1 | proved | only of what terms/rounds takes from it (next_same), from ten other laws about substitutions: `known/` in the proofs download | none named |
| [`fewer_variables`](fewer_variables.chyp) | filling in a term for a variable uses the variable up | 2 | proved | yes: `unification/variables`, about 170 steps, in `known/` of the proofs download | yes |
| [`first_difference`](first_difference.chyp) | the first difference of two terms (Robinson's disagreement set) | 6 | proved | yes, of all six: `unification/first`, 450 steps, in `known/` of the proofs download | none named |
| [`goldbach_beyond`](goldbach_beyond.chyp) | Goldbach's conjecture above 4 * 10^18. Nobody has proved it. This is all of the conjecture that is still open | 1 | believed | none | none named |
| [`goldbach_checked`](goldbach_checked.chyp) | Goldbach's conjecture holds up to 4 * 10^18. This is a computation | 2 | proved | none | none named |
| [`grh_near`](grh_near.chyp) | a prime close below every number up to 10^20, if the generalized Riemann hypothesis holds (from Schoenfeld's bound) | 2 | proved | none | none named |
| [`grh_ternary`](grh_ternary.chyp) | three primes for odd numbers above 10^20, if the generalized Riemann hypothesis holds (Zinoviev) | 2 | proved | none | none named |
| [`inductive_semirings`](inductive_semirings.chyp) | tables of weights from 0 to infinity are a symmetric inductive *-semiring | 6 | proved | none | none named |
| [`mertens`](mertens.chyp) | Mertens's second theorem, with numbers | 2 | proved | none | yes |
| [`occurs_check`](occurs_check.chyp) | the occurs check | 1 | proved | yes: `unification/filling`, about 100 steps, in `known/` of the proofs download | yes |
| [`presburger`](presburger.chyp) | Presburger's theorem (the arithmetic of whole numbers with sums and order, without products) | 14 | proved | yes, of all of them, from three laws and those of adding and taking away: `unification/order`, 152 steps, in `known/` of the proofs download | none named |
| [`solved_form`](solved_form.chyp) | a solution goes through the equations that it solves | 1 | proved | yes: `unification/filling`, about 100 steps, in `known/` of the proofs download | yes |
| [`unification`](unification.chyp) | the unification theorem | 2 | proved | none | yes |

## Nobody has read the original source for this (40)

| File | Theorem | Rules | Kind | Our own proof | Formal proof elsewhere |
|---|---|---|---|---|---|
| [`bertrand`](bertrand.chyp) | Bertrand's postulate | 2 | proved | none | yes |
| [`bezout`](bezout.chyp) | Bezout's identity | 1 | proved | yes: `numbers/bezout` in `known/` of the proofs download | yes |
| [`bombieri_vinogradov`](bombieri_vinogradov.chyp) | Bombieri and Vinogradov | 1 | proved | none | none named |
| [`bombieri_vinogradov_primes`](bombieri_vinogradov_primes.chyp) | Bombieri and Vinogradov, for the number of primes | 1 | proved | none | none named |
| [`brun_titchmarsh`](brun_titchmarsh.chyp) | Brun and Titchmarsh, with the constant of Montgomery and Vaughan | 1 | proved | none | none named |
| [`by_cases`](by_cases.chyp) | proof by cases, with Hilbert's epsilon | 15 | proved | none | yes |
| [`cantor_bernstein`](cantor_bernstein.chyp) | two sets with a one-to-one map each way have the same size (Cantor and Bernstein) | 2 | proved | none | yes |
| [`chen_lower`](chen_lower.chyp) | a lower bound for Chen's first count, from the linear sieve (Jurkat and Richert; Bombieri and Vinogradov) | 3 | proved | none | none named |
| [`chen_middle`](chen_middle.chyp) | an upper bound for Chen's second count, from the linear sieve | 1 | proved | none | none named |
| [`chen_switch`](chen_switch.chyp) | an upper bound for Chen's third count: Chen's switching principle, and the linear sieve | 1 | proved | none | none named |
| [`composition`](composition.chyp) | composition of substitutions | 1 | proved | yes: `unification/substitutions`, about 300 steps, in `known/` of the proofs download | yes |
| [`confluence`](confluence.chyp) | orthogonal higher-order rewrite systems are confluent (Nipkow, 1993; for combinatory reduction systems Klop, 1980) | 1 | proved | none | none named |
| [`cook_levin`](cook_levin.chyp) | SAT is NP-complete (Cook and Levin) | 2 | proved | none | yes |
| [`dirichlet`](dirichlet.chyp) | Dirichlet's theorem on primes in arithmetic progressions | 1 | proved | none | yes |
| [`enumeration`](enumeration.chyp) | the enumeration theorem (there is a universal program) | 1 | proved | none | yes |
| [`euler_criterion`](euler_criterion.chyp) | Euler's criterion | 3 | proved | none | yes |
| [`exponents`](exponents.chyp) | a number is known by the exponents of its primes, and gcd, lcm and products are min, max and + of them | 28 | proved | yes, of nearly all: `numbers/divisors` and `granted/gcd_lcm` in `known/` of the proofs download | yes |
| [`factorization`](factorization.chyp) | the fundamental theorem of arithmetic | 6 | proved | none | yes |
| [`global_functions`](global_functions.chyp) | the global functions on the prime spectrum of a commutative ring A are the elements of A | 4 | proved | none | yes |
| [`if_then_else`](if_then_else.chyp) | the axioms of "if a then x else y" with a test for equality are complete (Jackson and Stokes) | 15 | proved | none | none named |
| [`least_model`](least_model.chyp) | what follows from clauses is the least that obeys them (the least model) | 18 | proved | none | none named |
| [`lucas_lehmer`](lucas_lehmer.chyp) | the Lucas-Lehmer test, the half that says "is prime" | 2 | proved | none | yes |
| [`no_occurrence`](no_occurrence.chyp) | a variable that is not in a term | 2 | proved | yes: `unification/filling` and `unification/variables`, in `known/` of the proofs download | yes |
| [`order`](order.chyp) | the order of a number divides exactly the exponents that give 1 | 1 | proved | none | yes |
| [`pocklington`](pocklington.chyp) | Pocklington's criterion | 1 | proved | none | yes |
| [`polynomials`](polynomials.chyp) | polynomials that are equal have equal values | 24 | proved | yes: `numbers/bezout`, `numbers/powers` and `primes/perfect` in `known/` of the proofs download | yes |
| [`prime_count`](prime_count.chyp) | Chebyshev's lower bound for the number of primes up to n | 3 | proved | none | yes |
| [`prime_reciprocals`](prime_reciprocals.chyp) | the sum of 1/p over all primes p is infinite | 3 | proved | none | yes |
| [`primitive_root`](primitive_root.chyp) | every prime has a primitive root | 2 | proved | none | yes |
| [`program_operations`](program_operations.chyp) | programs can be put together by a program | 9 | proved | none | yes |
| [`quadratic_reciprocity`](quadratic_reciprocity.chyp) | quadratic reciprocity, where one prime is 1 modulo 4 | 1 | proved | none | yes |
| [`rogers`](rogers.chyp) | Rogers's fixed-point theorem | 1 | proved | none | yes |
| [`smn`](smn.chyp) | the s-m-n theorem, for one parameter and one input | 3 | proved | none | yes |
| [`spiders`](spiders.chyp) | relations are a special commutative Frobenius algebra | 9 | proved | none | none named |
| [`square_of_two`](square_of_two.chyp) | when 2 is a square modulo a prime (the second supplement to quadratic reciprocity) | 1 | proved | none | yes |
| [`star`](star.chyp) | regular expressions with the same language give the same relation | 11 | proved | ours for three, from the axioms of relations/repeat, 795 steps: `known/` in the proofs download (turn_star, star_open, denesting); the archive's for the others | yes |
| [`sum_of_divisors`](sum_of_divisors.chyp) | the sum of the divisors of a number | 5 | proved | none | yes |
| [`totient`](totient.chyp) | Euler's theorem, and the values of Euler's totient | 4 | proved | none | yes |
| [`truth_tables`](truth_tables.chyp) | completeness of propositional logic (truth tables) | 77 | proved | yes, of all of them, in `known/` of the proofs download, by asking one condition after another | none named |
| [`wilson`](wilson.chyp) | Wilson's theorem, in both directions | 4 | proved | none | yes |

## No original source is named: it follows from another theorem (38)

| File | Theorem | Rules | Kind | Our own proof | Formal proof elsewhere |
|---|---|---|---|---|---|
| [`archimedes`](archimedes.chyp) | some number 1, 2, 3 ... is at least x (Archimedes) | 1 | proved | none | yes |
| [`basic_programs`](basic_programs.chyp) | some functions are computable | 4 | proved | none | yes |
| [`characteristic_polynomial`](characteristic_polynomial.chyp) | what the coefficients of the characteristic polynomial of a matrix say | 5 | proved | none | yes |
| [`common_divisor`](common_divisor.chyp) | the step of Euclid's algorithm | 2 | proved | none | yes |
| [`complex_numbers`](complex_numbers.chyp) | there are the complex numbers, and cos, sin and pi | 13 | proved | none | yes |
| [`even_or_odd`](even_or_odd.chyp) | every number is even or odd | 1 | proved | none | yes |
| [`factorial`](factorial.chyp) | a number divides the factorial of every number that is not smaller | 4 | proved | none | yes |
| [`function_of_choice`](function_of_choice.chyp) | a function of a choice is a choice of its values | 53 | proved | none | yes |
| [`function_of_choice_core`](function_of_choice_core.chyp) | a function of a choice is a choice of its values, for the boxes of core/ and standard/ | 26 | proved | none | yes |
| [`function_of_choice_sets`](function_of_choice_sets.chyp) | a function of a choice is a choice of its values, for the boxes of core/finite_sets | 2 | proved | none | yes |
| [`greatest`](greatest.chyp) | the greater of two numbers | 8 | proved | none | yes |
| [`induction`](induction.chyp) | induction over the numbers 1, 2, 3 ... | 2 | proved | none | yes |
| [`least_number`](least_number.chyp) | every set of numbers 0, 1, 2 ... that has a member has a least one | 4 | proved | none | yes |
| [`limited_difference`](limited_difference.chyp) | laws of the difference that stops at 0 | 5 | proved | none | yes |
| [`maximum`](maximum.chyp) | laws of the greater of two numbers | 5 | proved | none | yes |
| [`one_sided_inverse`](one_sided_inverse.chyp) | for square matrices, an inverse on one side is an inverse on both | 2 | proved | none | yes |
| [`order_next`](order_next.chyp) | what is at most k + 1 | 2 | proved | none | yes |
| [`order_total`](order_total.chyp) | the order of the numbers is total | 1 | proved | none | yes |
| [`polynomial_values`](polynomial_values.chyp) | the value of a polynomial at a number keeps sums and products | 7 | proved | none | yes |
| [`polynomials_by_degree`](polynomials_by_degree.chyp) | Euler's identity for homogeneous polynomials, and the derivative lowers the degree by one | 2 | proved | none | yes |
| [`positive_numbers`](positive_numbers.chyp) | laws of sums, products and powers of the numbers 1, 2, 3 ... | 11 | proved | none | yes |
| [`powers_in_monoids`](powers_in_monoids.chyp) | laws of powers in a monoid | 5 | proved | none | yes |
| [`powers_of_two`](powers_of_two.chyp) | 2^(m + n) = 2^m 2^n | 1 | proved | none | yes |
| [`prime_induction`](prime_induction.chyp) | induction by primes over the numbers 1, 2, 3 ... | 2 | proved | none | yes |
| [`prime_list`](prime_list.chyp) | every number above 1 is the product of a list of primes | 3 | proved | none | yes |
| [`prime_power`](prime_power.chyp) | a divisor of p^(k + 1) that doesn't divide p^k is p^(k + 1) | 1 | proved | none | yes |
| [`primorial`](primorial.chyp) | the product of the primes up to n is less than 4^n | 3 | proved | none | yes |
| [`program_control`](program_control.chyp) | programs with a choice and programs that repeat can be made by a program | 6 | proved | none | yes |
| [`real_numbers`](real_numbers.chyp) | there are the real numbers, and exp and log on them | 12 | proved | none | yes |
| [`rising`](rising.chyp) | a sequence of real numbers that rises and has a bound has a limit | 1 | proved | none | yes |
| [`smallest_factor`](smallest_factor.chyp) | the smallest prime factor | 3 | proved | none | yes |
| [`square_part`](square_part.chyp) | every number is a square times a number without square factors, in only one way | 3 | proved | none | yes |
| [`subgroup_index`](subgroup_index.chyp) | sizes and indices of subgroups multiply | 6 | proved | none | yes |
| [`subtraction`](subtraction.chyp) | a difference | 1 | proved | none | yes |
| [`sum_over_image`](sum_over_image.chyp) | a sum over the image of a set under a one-to-one map is the sum over the set | 3 | proved | none | yes |
| [`sums`](sums.chyp) | laws of sums and products | 6 | proved | none | yes |
| [`totient_bound`](totient_bound.chyp) | totient(n) is less than n, and it is n - 1 only for a prime | 2 | proved | none | yes |
| [`whole_numbers`](whole_numbers.chyp) | the whole numbers are a ring | 6 | proved | none | yes |

103 files with 570 rules. 13 have a proof of ours, at least in part.
