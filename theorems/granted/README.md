# Known theorems that are used here without a proof

`tools/granted.py` writes this list from the files. Each file says where the theorem is proved, and who read what.
A theorem with no proof of ours is open work. The groups say who has read the original source, a paper or a book. Where nobody has, the statement
comes from a formal proof elsewhere, or from another text: the line `Checked` of the file says which.

## The original source was read (10)

| File | Theorem | Rules | Kind | Our own proof | Formal proof elsewhere |
|---|---|---|---|---|---|
| [`division`](division.chyp) | division with remainder | 2 | proved | none | yes |
| [`ending`](ending.chyp) | a typed lambda calculus with rules ends, if each rule calls its function only on something smaller (Blanqui, 2018, Theorem 1) | 1 | proved | none | none named |
| [`extension`](extension.chyp) | sign extension and zero extension keep the number | 2 | proved | none | yes |
| [`invariant_weight`](invariant_weight.chyp) | the von Mangoldt weight is not changed by the von Mangoldt chain | 2 | proved | none | none named |
| [`mangoldt_sum`](mangoldt_sum.chyp) | the von Mangoldt function adds up to the logarithm | 1 | proved | none | yes |
| [`platt_check`](platt_check.chyp) | Platt's check of the generalized Riemann hypothesis, for characters of small modulus and up to some height. This is a computation | 8 | proved | none | yes |
| [`prime_ladder`](prime_ladder.chyp) | a ladder of primes up to 10^27. This is a computation | 3 | proved | none | yes |
| [`remainder`](remainder.chyp) | division with remainder, for the numbers 1, 2, 3 ... | 2 | proved | none | yes |
| [`ternary_large`](ternary_large.chyp) | the ternary Goldbach conjecture for large numbers, given Platt's check (Vinogradov without a bound, Helfgott from 10^27) | 3 | proved | none | yes |
| [`weight_size`](weight_size.chyp) | the von Mangoldt weight is close to 1/(n log n) | 3 | proved | none | none named |

## The original source was only read through a summary (11)

| File | Theorem | Rules | Kind | Our own proof | Formal proof elsewhere |
|---|---|---|---|---|---|
| [`elimination`](elimination.chyp) | variable elimination | 1 | proved | only of what terms/rounds takes from it (next_same), from ten other laws about substitutions: `known/` in the proofs download | none named |
| [`fewer_variables`](fewer_variables.chyp) | filling in a term for a variable uses the variable up | 2 | proved | yes: `unification/variables`, about 170 steps, in `known/` of the proofs download | yes |
| [`first_difference`](first_difference.chyp) | the first difference of two terms (Robinson's disagreement set) | 6 | proved | yes, of all six: `unification/first`, 450 steps, in `known/` of the proofs download | none named |
| [`goldbach_beyond`](goldbach_beyond.chyp) | Goldbach's conjecture above 4 * 10^18. Nobody has proved it. This is all of the conjecture that is still open | 1 | believed | none | none named |
| [`goldbach_checked`](goldbach_checked.chyp) | Goldbach's conjecture holds up to 4 * 10^18. This is a computation | 2 | proved | none | none named |
| [`inductive_semirings`](inductive_semirings.chyp) | tables of weights from 0 to infinity are a symmetric inductive *-semiring | 6 | proved | none | none named |
| [`mertens`](mertens.chyp) | Mertens's second theorem, with numbers | 2 | proved | none | none named |
| [`occurs_check`](occurs_check.chyp) | the occurs check | 1 | proved | yes: `unification/filling`, about 100 steps, in `known/` of the proofs download | yes |
| [`presburger`](presburger.chyp) | Presburger's theorem (the arithmetic of whole numbers with sums and order, without products) | 14 | proved | yes, of all of them, from three laws and those of adding and taking away: `unification/order`, 152 steps, in `known/` of the proofs download | none named |
| [`solved_form`](solved_form.chyp) | a solution goes through the equations that it solves | 1 | proved | yes: `unification/filling`, about 100 steps, in `known/` of the proofs download | yes |
| [`unification`](unification.chyp) | the unification theorem | 2 | proved | none | yes |

## Nobody has read the original source for this (92)

| File | Theorem | Rules | Kind | Our own proof | Formal proof elsewhere |
|---|---|---|---|---|---|
| [`admissible_data`](admissible_data.chyp) | the sizes of the admissible data in the proof of the Riemann hypothesis | 7 | proved | none | yes |
| [`auxiliary_forms`](auxiliary_forms.chyp) | cheap forms complete a family (in Theorem C of the proof of the Riemann hypothesis) | 1 | proved | none | yes |
| [`auxiliary_primes`](auxiliary_primes.chyp) | auxiliary primes (in the proof of the Riemann hypothesis, for good twists) | 2 | proved | none | yes |
| [`bertrand`](bertrand.chyp) | Bertrand's postulate | 2 | proved | none | yes |
| [`bezout`](bezout.chyp) | Bezout's identity | 1 | proved | yes: `numbers/bezout` in `known/` of the proofs download | yes |
| [`bound_from_remainder`](bound_from_remainder.chyp) | from the main inequality to a bound for primes (in the proof of the Riemann hypothesis) | 1 | proved | none | yes |
| [`by_cases`](by_cases.chyp) | proof by cases, with Hilbert's epsilon | 15 | proved | none | yes |
| [`cantor_bernstein`](cantor_bernstein.chyp) | two sets with a one-to-one map each way have the same size (Cantor and Bernstein) | 2 | proved | none | yes |
| [`chen_lower`](chen_lower.chyp) | a lower bound for Chen's first count, from the linear sieve (Jurkat and Richert; Bombieri and Vinogradov) | 3 | proved | none | none named |
| [`chen_middle`](chen_middle.chyp) | an upper bound for Chen's second count, from the linear sieve | 1 | proved | none | none named |
| [`chen_switch`](chen_switch.chyp) | an upper bound for Chen's third count: Chen's switching principle, and the linear sieve | 1 | proved | none | none named |
| [`cleared_families`](cleared_families.chyp) | combinations of a family that are integral at the primes (in Theorem C of the proof of the Riemann hypothesis) | 9 | proved | none | yes |
| [`comparison_operators`](comparison_operators.chyp) | what clears the denominators of the lifts (in Theorem C of the proof of the Riemann hypothesis) | 5 | proved | none | yes |
| [`completed_families`](completed_families.chyp) | a family completed by cheap forms (in Theorem C of the proof of the Riemann hypothesis) | 6 | proved | none | yes |
| [`composite_lifts`](composite_lifts.chyp) | the images of source forms, divided by what they gain (in Theorem A of the proof of the Riemann hypothesis) | 8 | proved | none | yes |
| [`composition`](composition.chyp) | composition of substitutions | 1 | proved | yes: `unification/substitutions`, about 300 steps, in `known/` of the proofs download | yes |
| [`confluence`](confluence.chyp) | orthogonal higher-order rewrite systems are confluent (Nipkow, 1993; for combinatory reduction systems Klop, 1980) | 1 | proved | none | none named |
| [`cook_levin`](cook_levin.chyp) | SAT is NP-complete (Cook and Levin) | 2 | proved | none | yes |
| [`determinants`](determinants.chyp) | determinants of whole matrices, of blocks and of inner products of combinations | 9 | proved | none | yes |
| [`dirichlet`](dirichlet.chyp) | Dirichlet's theorem on primes in arithmetic progressions | 1 | proved | none | yes |
| [`enough_forms`](enough_forms.chyp) | few maps of a family that spreads span almost everything (in Theorem B of the proof of the Riemann hypothesis) | 3 | proved | none | yes |
| [`enumeration`](enumeration.chyp) | the enumeration theorem (there is a universal program) | 1 | proved | none | yes |
| [`euler_criterion`](euler_criterion.chyp) | Euler's criterion | 3 | proved | none | yes |
| [`euler_factors`](euler_factors.chyp) | a new place multiplies twisted L-values by Euler factors (in the twisting theorem, in the proof of the Riemann hypothesis) | 1 | proved | none | yes |
| [`exponents`](exponents.chyp) | a number is known by the exponents of its primes, and gcd, lcm and products are min, max and + of them | 28 | proved | yes, of nearly all: `numbers/divisors` and `granted/gcd_lcm` in `known/` of the proofs download | yes |
| [`factorization`](factorization.chyp) | the fundamental theorem of arithmetic | 6 | proved | none | yes |
| [`few_collisions`](few_collisions.chyp) | collisions are few at most primes (in Theorem A of the proof of the Riemann hypothesis) | 1 | proved | none | yes |
| [`functional_equation`](functional_equation.chyp) | the functional equation of Dirichlet L-functions, for their zeros | 1 | proved | none | yes |
| [`galois_representations`](galois_representations.chyp) | Galois representations attached to eigenforms and to Hecke characters | 1 | proved | none | yes |
| [`good_lattices`](good_lattices.chyp) | the main summands have lattices that fill all matrices (in the twisting theorem, in the proof of the Riemann hypothesis) | 1 | proved | none | yes |
| [`gram_determinants`](gram_determinants.chyp) | Gram determinants of families of target forms (in Theorem C of the proof of the Riemann hypothesis) | 3 | proved | none | yes |
| [`hecke_divisors`](hecke_divisors.chyp) | elementary divisors of Hecke operators (in Theorem A of the proof of the Riemann hypothesis) | 1 | proved | none | yes |
| [`hecke_values`](hecke_values.chyp) | what the Hecke values of one lift cost (in Theorem C of the proof of the Riemann hypothesis) | 2 | proved | none | yes |
| [`height_products`](height_products.chyp) | the height of a product of several families | 1 | proved | none | yes |
| [`if_then_else`](if_then_else.chyp) | the axioms of "if a then x else y" with a test for equality are complete (Jackson and Stokes) | 15 | proved | none | none named |
| [`integral_measures`](integral_measures.chyp) | twisted L-values are integral measures (in the twisting theorem, in the proof of the Riemann hypothesis) | 1 | proved | none | yes |
| [`lattice_terms`](lattice_terms.chyp) | what symmetry, local conditions and inertia cost a lattice (in the twisting theorem, in the proof of the Riemann hypothesis) | 12 | proved | none | yes |
| [`least_model`](least_model.chyp) | what follows from clauses is the least that obeys them (the least model) | 18 | proved | none | none named |
| [`level_lifts`](level_lifts.chyp) | the composite lift at the level N (in Theorem A of the proof of the Riemann hypothesis) | 2 | proved | none | yes |
| [`lift_denominators`](lift_denominators.chyp) | short Selmer groups bound denominators of lifts (in the proof of the Riemann hypothesis, for good twists) | 2 | proved | none | yes |
| [`lift_losses`](lift_losses.chyp) | what a composite lift loses at a prime (in Theorem A of the proof of the Riemann hypothesis) | 6 | proved | none | yes |
| [`lift_operators`](lift_operators.chyp) | comparison operators between the lifts at two twists (in Theorem C of the proof of the Riemann hypothesis) | 18 | proved | none | yes |
| [`lift_sizes`](lift_sizes.chyp) | the size of the composite lift (in Theorem A of the proof of the Riemann hypothesis) | 1 | proved | none | yes |
| [`local_defects`](local_defects.chyp) | local classes lose little (in the proof of the Riemann hypothesis, for good twists) | 1 | proved | none | yes |
| [`long_form_sizes`](long_form_sizes.chyp) | sizes used for Theorem C of the proof of the Riemann hypothesis | 6 | proved | none | yes |
| [`lucas_lehmer`](lucas_lehmer.chyp) | the Lucas-Lehmer test, the half that says "is prime" | 2 | proved | none | yes |
| [`lvalue_systems`](lvalue_systems.chyp) | a measure of L-values gives a Stickelberger system (in the twisting theorem, in the proof of the Riemann hypothesis) | 13 | proved | none | yes |
| [`main_summands`](main_summands.chyp) | the Galois representations behind the lifts (in the proof of the Riemann hypothesis, for good twists) | 1 | proved | none | yes |
| [`marked_lifts`](marked_lifts.chyp) | Hecke operators win back what collisions cost (in Theorem A of the proof of the Riemann hypothesis) | 1 | proved | none | yes |
| [`measure_values`](measure_values.chyp) | when a measure gives ratios of L-values (in the twisting theorem, in the proof of the Riemann hypothesis) | 2 | proved | none | yes |
| [`no_occurrence`](no_occurrence.chyp) | a variable that is not in a term | 2 | proved | yes: `unification/filling` and `unification/variables`, in `known/` of the proofs download | yes |
| [`number_sizes`](number_sizes.chyp) | sizes of numbers at all places, and the height of a family | 23 | proved | none | yes |
| [`one_sided_criterion`](one_sided_criterion.chyp) | a one-sided bound for primes keeps zeros away (Landau's lemma, in the proof of the Riemann hypothesis) | 1 | proved | none | yes |
| [`operators`](operators.chyp) | determinants and eigenvalues of operators | 4 | proved | none | yes |
| [`order`](order.chyp) | the order of a number divides exactly the exponents that give 1 | 1 | proved | none | yes |
| [`period_norms`](period_norms.chyp) | the square of a period in rank two is an L-value (in the twisting theorem, in the proof of the Riemann hypothesis) | 1 | proved | none | yes |
| [`pocklington`](pocklington.chyp) | Pocklington's criterion | 1 | proved | none | yes |
| [`poincare_moments`](poincare_moments.chyp) | from the unfolded series: the Poincare map is almost an isometry and its translates spread (in Theorem B of the proof of the Riemann hypothesis) | 4 | proved | none | yes |
| [`poincare_series`](poincare_series.chyp) | the Poincare series unfold, bad types are rare, and the target is not too large (in Theorem B of the proof of the Riemann hypothesis) | 3 | proved | none | yes |
| [`polynomials`](polynomials.chyp) | polynomials that are equal have equal values | 24 | proved | yes: `numbers/bezout`, `numbers/powers` and `primes/perfect` in `known/` of the proofs download | yes |
| [`prime_count`](prime_count.chyp) | Chebyshev's lower bound for the number of primes up to n | 3 | proved | none | yes |
| [`prime_reciprocals`](prime_reciprocals.chyp) | the sum of 1/p over all primes p is infinite | 3 | proved | none | yes |
| [`prime_sums`](prime_sums.chyp) | sums over finite sets of primes (in the proof of the Riemann hypothesis, for good twists) | 2 | proved | none | yes |
| [`primitive_root`](primitive_root.chyp) | every prime has a primitive root | 2 | proved | none | yes |
| [`product_formula`](product_formula.chyp) | the product formula, as a bound | 1 | proved | none | yes |
| [`program_operations`](program_operations.chyp) | programs can be put together by a program | 9 | proved | none | yes |
| [`quadratic_reciprocity`](quadratic_reciprocity.chyp) | quadratic reciprocity, where one prime is 1 modulo 4 | 1 | proved | none | yes |
| [`ribet_columns`](ribet_columns.chyp) | the Ribet element (in the proof of the Riemann hypothesis, for good twists) | 1 | proved | none | yes |
| [`rogers`](rogers.chyp) | Rogers's fixed-point theorem | 1 | proved | none | yes |
| [`roots_of_unity`](roots_of_unity.chyp) | small values at a point give small values at roots of unity (in the twisting theorem, in the proof of the Riemann hypothesis) | 3 | proved | none | yes |
| [`seesaw`](seesaw.chyp) | the seesaw identity (in Theorem A of the proof of the Riemann hypothesis) | 2 | proved | none | yes |
| [`selmer_lattices`](selmer_lattices.chyp) | lattices with few costs give Selmer groups with local conditions (in the twisting theorem, in the proof of the Riemann hypothesis) | 2 | proved | none | yes |
| [`short_forms`](short_forms.chyp) | short source forms span (in Theorem A of the proof of the Riemann hypothesis) | 6 | proved | none | yes |
| [`smn`](smn.chyp) | the s-m-n theorem, for one parameter and one input | 3 | proved | none | yes |
| [`spiders`](spiders.chyp) | relations are a special commutative Frobenius algebra | 9 | proved | none | none named |
| [`square_of_two`](square_of_two.chyp) | when 2 is a square modulo a prime (the second supplement to quadratic reciprocity) | 1 | proved | none | yes |
| [`star`](star.chyp) | regular expressions with the same language give the same relation | 11 | proved | ours for three, from the axioms of relations/repeat, 795 steps: `known/` in the proofs download (turn_star, star_open, denesting); the archive's for the others | yes |
| [`sum_of_divisors`](sum_of_divisors.chyp) | the sum of the divisors of a number | 5 | proved | none | yes |
| [`theta_norms`](theta_norms.chyp) | the norm of a theta lift is an L-value (in the twisting theorem, in the proof of the Riemann hypothesis) | 1 | proved | none | yes |
| [`tied_primes`](tied_primes.chyp) | few primes that make the Selmer groups short (in the twisting theorem, in the proof of the Riemann hypothesis) | 1 | proved | none | yes |
| [`totient`](totient.chyp) | Euler's theorem, and the values of Euler's totient | 4 | proved | none | yes |
| [`truth_tables`](truth_tables.chyp) | completeness of propositional logic (truth tables) | 77 | proved | yes, of all of them, in `known/` of the proofs download, by asking one condition after another | none named |
| [`twist_characters`](twist_characters.chyp) | roots of unity give an m-fold twist (in the twisting theorem, in the proof of the Riemann hypothesis) | 5 | proved | none | yes |
| [`twist_gluing`](twist_gluing.chyp) | twists at all places make a regular family (in the proof of the Riemann hypothesis, for good twists) | 2 | proved | none | yes |
| [`twist_losses`](twist_losses.chyp) | what is lost at the primes is little (in the proof of the Riemann hypothesis, for good twists) | 8 | proved | none | yes |
| [`twist_measures`](twist_measures.chyp) | when ratios of L-values come from measures (in the twisting theorem, in the proof of the Riemann hypothesis) | 1 | proved | none | yes |
| [`twist_polynomials`](twist_polynomials.chyp) | polynomials whose values bound the twisted Selmer groups (in the twisting theorem, in the proof of the Riemann hypothesis) | 3 | proved | none | yes |
| [`twist_ratios`](twist_ratios.chyp) | the chain of lifts and the scalars of cheap forms, by ratios of Hecke values (in Theorem C of the proof of the Riemann hypothesis) | 10 | proved | none | yes |
| [`twisted_lvalues`](twisted_lvalues.chyp) | L-values of twists, at points from 1 on (in the twisting theorem, in the proof of the Riemann hypothesis) | 3 | proved | none | yes |
| [`twisting`](twisting.chyp) | a modulus that is auxiliary at l is prime to l (in the proof of the Riemann hypothesis, for good twists) | 1 | proved | none | yes |
| [`wilson`](wilson.chyp) | Wilson's theorem, in both directions | 4 | proved | none | yes |
| [`zeta_zeros`](zeta_zeros.chyp) | the zeros of the Riemann zeta function outside the critical strip are -2, -4, -6 ... | 1 | proved | none | yes |

## No original source is named: it follows from another theorem (23)

| File | Theorem | Rules | Kind | Our own proof | Formal proof elsewhere |
|---|---|---|---|---|---|
| [`basic_programs`](basic_programs.chyp) | some functions are computable | 4 | proved | none | yes |
| [`common_divisor`](common_divisor.chyp) | the step of Euclid's algorithm | 2 | proved | none | yes |
| [`even_or_odd`](even_or_odd.chyp) | every number is even or odd | 1 | proved | none | yes |
| [`function_of_choice`](function_of_choice.chyp) | a function of a choice is a choice of its values | 45 | proved | none | yes |
| [`greatest`](greatest.chyp) | the greater of two numbers | 8 | proved | none | yes |
| [`induction`](induction.chyp) | induction over the numbers 1, 2, 3 ... | 2 | proved | none | yes |
| [`least_number`](least_number.chyp) | every set of numbers 0, 1, 2 ... that has a member has a least one | 4 | proved | none | yes |
| [`limited_difference`](limited_difference.chyp) | laws of the difference that stops at 0 | 5 | proved | none | yes |
| [`maximum`](maximum.chyp) | laws of the greater of two numbers | 5 | proved | none | yes |
| [`order_total`](order_total.chyp) | the order of the numbers is total | 1 | proved | none | yes |
| [`positive_numbers`](positive_numbers.chyp) | laws of sums, products and powers of the numbers 1, 2, 3 ... | 11 | proved | none | yes |
| [`powers_of_two`](powers_of_two.chyp) | 2^(m + n) = 2^m 2^n | 1 | proved | none | yes |
| [`prime_list`](prime_list.chyp) | every number above 1 is the product of a list of primes | 3 | proved | none | yes |
| [`prime_power`](prime_power.chyp) | a divisor of p^(k + 1) that doesn't divide p^k is p^(k + 1) | 1 | proved | none | yes |
| [`primorial`](primorial.chyp) | the product of the primes up to n is less than 4^n | 3 | proved | none | yes |
| [`program_control`](program_control.chyp) | programs with a choice and programs that repeat can be made by a program | 6 | proved | none | yes |
| [`real_numbers`](real_numbers.chyp) | there are the real numbers, and exp and log on them | 12 | proved | none | yes |
| [`smallest_factor`](smallest_factor.chyp) | the smallest prime factor | 3 | proved | none | yes |
| [`square_part`](square_part.chyp) | every number is a square times a number without square factors, in only one way | 3 | proved | none | yes |
| [`subtraction`](subtraction.chyp) | a difference | 1 | proved | none | yes |
| [`sums`](sums.chyp) | laws of sums and products | 6 | proved | none | yes |
| [`totient_bound`](totient_bound.chyp) | totient(n) is less than n, and it is n - 1 only for a prime | 2 | proved | none | yes |
| [`whole_numbers`](whole_numbers.chyp) | the whole numbers are a ring | 6 | proved | none | yes |

136 files with 682 rules. 13 have a proof of ours, at least in part.
