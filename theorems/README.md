# The theorems of byssus

Like mathlib for Lean: proofs that nobody has to read, on top of general notions that everybody uses. It is pure mathematics, apart from the library that
programs import (`byssus/prelude`), and it needs no byssus, except to test two theories about its boxes: only [Chyp](https://github.com/akissinger/chyp), by Aleks Kissinger, a prover for string diagrams, which judges every step.

    pip install lark
    git clone https://github.com/akissinger/chyp /tmp/chyp && git -C /tmp/chyp checkout 3d2848361e261b07a86daaacf70b2b4b018affcf
    PYTHONPATH=/tmp/chyp python tools/check.py               # all of it, about 13 minutes on 4 cores, nearly all for unification/
    PYTHONPATH=/tmp/chyp python tools/check.py sets.russell --rules   # one theory, and what it assumes

## What to read, and what not

A theory is a folder with three files:

| File | What is in it | Who reads it |
|---|---|---|
| `given.chyp` | boxes, definitions, and the rules that are assumed | people |
| `says.chyp` | the theorems, without proofs | people, and other theories import it |
| `proof.chyp` | the proofs | Chyp |

`tools/check.py` makes that safe. It refuses a proof file that assumes something, gives a name a new meaning, defines a box by itself, proves
something else than `says.chyp` states, or rests on itself through other theories. For each theorem it follows which rules are used, through
all the theories below. It is what `lake comparator` does for Lean. `tests/test_check.py` has 23 false proofs and 10 false theories that
it must refuse, and breaks a real proof in 12 places.

What you still have to judge: that `says.chyp` says what you mean, that the rules in `given.chyp` are true, Chyp, and `tools/check.py`.

## The rising sea

Grothendieck's way: raise the general theory until the theorem is easy. A long proof is a sign that a notion is missing. Russell's
paradox was the first try here:

| | Steps of the theorem |
|---|---|
| straight from the axioms, found by a prover | 938 |
| from the notions below it | 22 |

The notion that did it: "one of the two, but not both" is the sum of a ring (`over_differ`). The tower:

| Theory | What it is about | Steps |
|---|---|---|
| `core/operations` | any operation, commutative or not, with a unit, with inverses: semigroups, monoids and groups | 43 |
| `core/maps` | maps that take one operation into another. Between groups they keep the unit and inverses | 33 |
| `core/rings` | any sum and product that go together, and rings. If X X = X for all X, the product is commutative (Stone) | 169 |
| `core/modules` | modules over any ring with a one, submodules, maps of modules and their kernels; that vectors add in any order follows from the other laws | 306 |
| `core/finite_sets` | finite sets made member by member, the sum over one, the image under a function, and "for every member"; the sum over the image of a one-to-one map is proved | 873 |
| `core/double_sums` | a sum over two finite sets in either order, and the number of members of a set | 270 |
| `core/module_sums` | a linear map, a scalar or a vector can be taken into a sum over a finite set | 218 |
| `core/commutative_rings` | any ring where the product can be turned around and has a unit | 27 |
| `core/subgroups` | subgroups by the element chosen from each coset, normal ones, quotients, kernels and images of maps of groups | 109 |
| `core/lattices` | any lattice, and the same one read from above, so what holds of joins holds of meets. One distributive law gives the other | 51 |
| `logic/boolean` | "and", "or", "not", from Huntington's axioms | 116 |
| `logic/copies` | copies whose ends are turned: they put the copies of any wires in another order in two steps. Only proofs use them | 4 |
| `logic/when` | "if x = y, then", for values, as one box with a question, from the known axioms of "if then else" with a test for equality | 62 |
| `logic/conditions` | a question inside another question can be asked first | 18 |
| `order/choice` | the larger and the smaller of two values, for any order where every two can be compared. The smaller is the larger one read from above | 189 |
| `core/functions` | functions as values: constant, one after another, the one that changes nothing, and that a function is known by its values | 59 |
| `core/fields` | any field, where 1/0 is 0 as in mathlib, and any field with an order | 220 |
| `core/recursion` | the natural numbers: a program done N times, and induction as one equation. Folds, sums of two numbers and loops are cases of it | 6 |
| `core/texts` | programs as values: running one, pairs of values, and the texts that both `unification/` and `core/programs` use, defined once | 7 |
| `core/programs` | the text that runs any program, also one that never ends | 3 |
| `core/pairs` | pairs and their halves | 11 |
| `core/categories` | categories, functors, and arrows with an inverse. A monoid is a category with one thing | 56 |
| `core/orders` | any partial order, and any adjunction between two (Galois connection), which gives another one read from above. In a lattice, the join is the least thing above both | 80 |
| `core/limits` | any category with a last thing, products and equalizers. Read backwards it has a first thing, sums and coequalizers | 119 |
| `core/fixed_points` | Lawvere's fixed point theorem: if a table has its diagonal, changed by T, as a row, then T leaves a value as it is | 115 |
| `categories/fitting` | any arrow with a wanted start or end, and where two arrows that fit start and end | 37 |
| `categories/adjoints` | adjoint functors by unit and counit: the arrows from L(A) to B are those from A to R(B), a functor has one right adjoint at most, and R after L is a monad | 386 |
| `categories/kleisli` | programs with an effect, one after the other, for any monad: associative, with a unit on both sides | 134 |
| `categories/yoneda` | the Yoneda lemma: a natural map is known by one value. For a monoid that is Cayley's theorem | 43 |
| `etcs/axioms`, `etcs/sets`, `etcs/truth`, `etcs/cantor`, `etcs/numbers`, `etcs/induction`, `etcs/adding`, `etcs/subsets`, `etcs/power`, `etcs/commuting`, `etcs/names`, `etcs/images`, `etcs/one_to_one`, `etcs/same_size` | see Sets as maps below | 2,836 |
| `order/absorption` | in a lattice, X and X is X, from the two absorption laws alone | 8 |
| `algebra/groups`, `algebra/squares`, `algebra/bands`, `algebra/eckmann_hilton` | groups from fewer axioms, and three classic theorems about one or two operations | 84 |
| `relations/basics` | relations, from Tarski's axioms | 106 |
| `relations/inside` | "all that is related to x is related to y", for any relation | 130 |
| `relations/single` | relations that give one value at most, made from any relation | 82 |
| `relations/solutions` | where two relations give the same, for any two: solving an equation | 69 |
| `relations/most_general` | solving part of an equation first, and then what is left, gives the most general solution | 2 |
| `relations/repeat` | doing R again and again, with induction as an equation (Pratt, 1990). The equations of regular expressions come from one known theorem, in `granted/star` | 31 |
| `relations/slide` | steps that slide past a relation: if x; s = y; x, then x; star(s) = star(y); x | 41 |
| `relations/loops` | rounds and a way out: what every round keeps, the loop keeps | 23 |
| `relations/antichains` | sets of which none is reached from another, for any relation: a walk meets one at most once | 152 |
| `relations/until` | a loop with rounds that give one value gives one value | 55 |
| `relations/pairs` | pairs from two projections | 87 |
| `relations/fixed` | constants, and maps made from maps | 74 |
| `relations/graphs` | when two maps give the same | 114 |
| `relations/maps` | `map(X) = X` says that X gives exactly one value. What holds for maps, once for programs, sets and processes | 58 |
| `relations/seen` | from what holds of a pair to a relation between its halves | 43 |
| `relations/trees` | programs that do the same on both halves of a pair: one step | 131 |
| `relations/tree_induction` | induction for them: what one step keeps, the program keeps | 31 |
| `relations/diagonal` | no column of a relation is the set of all x that are not related to themselves | 11 |
| `mirror/wires` | running a relation backwards by bending its wires, for any relation. A wire is a thing here, not a relation | 36 |
| `mirror/append` | `append`, from its two clauses in Prolog: how it takes a list apart | 13 |
| `computer/laws` | the laws of a computer (Pavlovic's monoidal computer), without saying how many answers a run gives. One proof each of partial evaluation, composition and Kleene's fixed points, for every language that keeps the laws | 49 |
| `computer/calls`, `computer/clauses` | lists of clauses, as in Prolog, keep those laws: every relation that clauses define has a program, and the evaluator is made of clauses itself | 66 |
| `computer/counts` | how long clauses take, as a second meaning of them: a goal follows within n. And what a clause with one, two or three goals takes | 29 |
| `computer/own_text` | the evaluator of clauses as a list of eleven clauses: each of them says what it should, within a count, and nothing false | 246 |
| `computer/evaluator` | so the evaluator, run on its own text, does what it does, and it takes at most a fixed factor longer than the clauses that it runs, one for each program | 224 |
| `computer/composition` | two programs of clauses, one after the other: the answers of the second for the answers of the first, and no others | 39 |
| `computer/halting`, `computer/rice` | no program tells which programs end, and none that always answers tells what programs do. One proof for programs and for clauses | 22 |
| `computer/time` | programs that run in polynomial time, one after the other, do so too. One proof for programs and for clauses, where a run may have many answers | 39 |
| `computer/overhead` | what two programs of clauses take, one after the other, with the evaluator run by itself: a sum of multiples of the two times, as `computer/time` asks | 89 |
| `computer/traces` | so the law of `computer/time` about two programs holds for clauses: a trace is an answer, with the time of its quickest derivation | 226 |
| `complexity/steps` | how many steps a program takes: a count that also charges for the size of all that is read, handed on and given | 6 |
| `complexity/quick` | programs that run in polynomial time. Two of them, one after the other, do so too | 26 |
| `complexity/hard` | if SAT turns into a problem with a quick program, so does every problem in NP. That SAT is NP-complete is granted | 2 |
| `computer/one_direction`, `computer/always` | what can't be added: one answer for each run and running backwards leave only one thing in the world, and if every run ends with one answer, true is false | 17 |
| `programs/run` | the relation that a program computes, where programs are data | 22 |
| `programs/values` | programs that are written down are values: a wire can carry them | 22 |
| `programs/compose` | programs made from programs, which is known to be possible | 30 |
| `programs/recursion` | the recursion theorem: a program can use its own text | 26 |
| `programs/fixed_point` | Kleene's second recursion theorem for any program, and Rogers's fixed points, from ours and a granted universal program | 41 |
| `programs/rogers` | the other way round: the recursion theorem from Rogers's and the s-m-n theorem, both granted | 25 |
| `programs/loops` | a choice between two programs, and a program that repeats: it does its rounds and nothing else | 39 |
| `programs/yields` | programs as sets: a program lets out what it gives on any input. Programs for the empty set, a pair and a union | 278 |
| `programs/invariants` | what every round of a program keeps, the program keeps | 49 |
| `programs/halting` | no program ends on exactly the programs that don't end on themselves | 2 |
| `terms/clue` | what solves an equation solves the first difference between its two sides | 151 |
| `terms/rounds` | a round of unification keeps the solutions | 189 |
| `terms/unification` | so does any number of rounds | 32 |
| `sets/russell` | the same for "is a member of" | 2 |
| `sets/extensionality` | axiom: sets with the same members are the same. There is at most one empty set, and one {x} | 44 |
| `sets/processes` | sets as processes that let things out, with Turchin's equality (1987). For them the axiom of extensionality is a theorem | 328 |
| `sets/programs` | the axioms of the empty set, pairs and union hold for these programs, with Turchin's equality, and they are regular | 144 |
| `sets/replacement` | for the same programs, replacement when a program finds y from x (Turchin's limited form), and separation | 239 |
| `sets/infinity` | a program lets out 0, 1, 2 ..., nothing else, and it is a regular set. So the axiom of infinity | 269 |
| `sets/power` | the set of the parts that a program can find, and no program gives the full power set: that needs an answer from outside | 420 |
| `sets/pairs` | axiom: all x and y have an ordered pair. First and second give one value | 17 |
| `algebra/group`, `algebra/halving` | values that can be added, and that have a half | 68 |
| `algebra/folds` | folds of any length, with any associative operation. The length is a wire and induction is one equation, so one theorem holds for every length | 136 |
| `algebra/pairings` | any map of two values that is additive in each: from one law, zero, signs and halves go through on both sides | 10 |
| `bilinear/tensor`, `bilinear/products` | what a list of products computes depends only on its sum in the tensor product, for any product that is linear on both sides | 23 |
| `algebra/scalars`, `algebra/totals` | numbers that multiply values, and sums of 1 to 16 values as one box | 69 |
| `algebra/sums` | sums of any length: the folds with addition, so the laws of `algebra/folds` hold for them | 97 |
| `algebra/additive` | a map that keeps the sum of two values keeps sums of any length. Taking a factor out and turning a double sum around are the same theorem | 32 |
| `matrices/products`, `matrices/three` | (A B) C = A (B C), for matrices of any size over any ring | 52 |
| `arrays/cells` | arrays with any number of axes: a value at each place, where a place is one wire. Broadcast, slices and all reshaping are one notion, a change of places | 87 |
| `arrays/ranks` | rank, as in APL and J: a map done along some axes. It is a functor, and a rank inside a rank is one rank | 74 |
| `arrays/numbered` | the number of axes as a number: ranks add up, and N + 1 axes are a loop over the first with N axes inside | 37 |
| `arrays/tensors` | sums over any shape, for any pair of operations like plus and times: the axes of a product of tensors can be added in any order | 201 |
| `arrays/jagged` | rows of any lengths in one long row, at any depth: D loops one inside the other give what one flat loop gives, for any operation with a unit | 66 |
| `arrays/loops` | loops with any program in them. A loop in a loop over rows of any lengths is one loop that keeps nothing of the rows, and with one operation that has a unit it is one flat loop | 28 |
| `matrices/strassen` | Strassen, 1969: two 2×2 matrices with 7 products, also when the entries are matrices | 114 |
| `mersenne/trial_P`, `mersenne/lucas_P` | 2^P - 1 is prime: for P = 3, 7 and 13 by trying every divisor, and for the same and 127 with one granted theorem | 134 |
| `numbers/divisors` | "divides", gcd and lcm for 1, 2, 3 ... Their laws are granted, by the exponents of primes (`granted/exponents`) | 3 |
| `numbers/primes` | Euclid's lemma for primes, two primes are apart or the same, and for any number there is a prime that doesn't divide it | 101 |
| `numbers/induction` | induction over 1, 2, 3 ... for any function, as two equations | 26 |
| `numbers/powers` | Fermat's little theorem, x^p + y^p = (x + y)^p modulo p, and gcd(2^a - 1, 2^b - 1) = 2^gcd(a, b) - 1 | 161 |
| `numbers/complex` | the complex numbers, with exp: exp(z + w) = exp(z) exp(w), the size of a product, and Euler's identity. That there are such numbers, with cos, sin and pi, is granted | 235 |
| `numbers/whole` | the numbers 1, 2, 3 ... among the whole numbers, so that theories about both stand in one | 61 |
| `weights/flows` | tables of weights: a flow that no step changes passes a set that no way meets twice at most once | 199 |
| `primes/primitive_sets` | Erdos problem 1196: sums over sets of numbers of which none divides another | 74 |
| `primes/mersenne` | a prime that divides 2^p - 1 is 2 k p + 1, for an odd prime p, and it is 1 or 7 modulo 8 | 190 |
| `primes/factorization` | what follows from unique factorization, which is granted: x divides y if it does so at every prime, and no square is a prime times a square | 28 |
| `primes/lucas_lehmer` | if 2^p - 1 passes the Lucas-Lehmer test, which is granted, it is prime in the sense of `numbers/primes`, and 2^(p - 1) (2^p - 1) is perfect | 34 |
| `primes/perfect` | the even perfect numbers are exactly 2^k (2^(k + 1) - 1) with the second factor prime (Euclid and Euler) | 239 |
| `primes/proth` | Proth's test for n = 2^e k + 1 with k < 2^e, from Pocklington's criterion, which is granted; and that 2 is prime | 323 |
| `primes/proth_test` | the same as a program runs it, for whole numbers: if k < 2^e and a^((n - 1) / 2) mod n is n - 1, then `is_prime(n)` is 1 | 97 |
| `primes/wilson` | Wilson's test as one equation: `is_prime(n)` is 1 exactly if (n - 1)! + 1 leaves the rest 0 | 35 |
| `primes/rsa` | RSA: for two different primes p and q, and e d = 1 modulo totient(p q), (x^e)^d is x modulo p q, for every x | 97 |
| `primes/goldbach` | Goldbach's conjecture as far as it goes without assuming it: if three primes add up to an even number, two of them add up to 2 less (Euler, 1742); and for two primes with sum 2 (m + 1), the totients add up to 2 m | 236 |
| `primes/ternary` | the ternary Goldbach theorem, every odd number above 5 is the sum of three primes, from the parts of its proof: large numbers (Helfgott, given Platt's check), Platt's check of zeros, a ladder of primes, and two primes up to 4 * 10^18. The conjecture about two primes is not used | 60 |
| `primes/ternary_grh` | the same from the generalized Riemann hypothesis, the way of 1997: if it holds, every odd number above 5 is the sum of three primes. The hypothesis is a condition of the theorem, not an assumption | 68 |
| `primes/in_classes` | the primes up to n by their remainder modulo q: the classes add up to all primes, and beyond q only classes without a factor in common with q have any. Von Mangoldt's function, and what the theorem of Bombieri and Vinogradov adds up | 317 |
| `primes/class_bounds` | what the known bounds say of one class: at most so many primes (Brun and Titchmarsh), at least one below 50 q^2 + 2 for q up to 1200, and li(n) / phi(q) up to a known error if the generalized Riemann hypothesis holds | 118 |
| `primes/sums_of_primes` | from it: every even number from 10 on is the sum of four primes, and every even number from 4 on is the sum of the totients of three primes; and what the computation up to 4 * 10^18 and Chen's theorem give | 70 |
| `primes/smallest_factor` | the smallest prime factor: if three primes or more make up x, the cube of the smallest is at most x | 165 |
| `primes/chen_kinds` | for a prime j, the kinds of numbers n - j in Chen's count, and that there are no others | 332 |
| `primes/chen_count` | Chen's weighted count as an equation, by induction: twice the numbers without small prime factors are those with a middle prime, three large ones, and the rare ones, and twice the good ones | 133 |
| `primes/chen_found` | if the first count is large enough, a prime and a product of at most two primes with sum n, by name | 370 |
| `primes/chen_weights` | the same for 2 x, in the form that Chen's theorem needs | 16 |
| `primes/chen` | Chen's theorem, every large enough even number is a prime and a product of at most two primes: his weighted count, which is proved here, and three bounds from the linear sieve | 169 |
| `primes/logarithms` | the logarithm of the product of the primes up to n, and that it is at most n log 4 (Chebyshev) | 7 |
| `primes/goldbach_follows` | Goldbach's conjecture from the computation up to 4 * 10^18 and from the part above it, which is **only believed**; and what follows: each number above 5 is the sum of three primes, and each even number is the sum of two totients of primes | 54 |
| `primes/goldbach_back` | the other direction (Euler, 1742): from three primes with an even sum, two primes with 2 less. So Goldbach's conjecture says the same as: every even number above 4 is the sum of three primes | 17 |
| `primes/three_primes` | every number above 5 is the sum of three primes. The odd half is the ternary theorem; the even half rests on Goldbach's conjecture, **only believed** above 4 * 10^18 | 52 |
| `primes/minus_one` | if an odd n divides a^(2^j) + 1, the order of a modulo n is 2^(j + 1). So a prime that divides x^2 + 1 is 1 modulo 4, and one that divides 2^(2^j) + 1 is 1 modulo 2^(j + 1). And Pepin's test for 2^e + 1 | 221 |
| `primes/residues` | squares modulo a prime p: a^((p - 1) / 2) is 1 or -1, and Pepin's test in full: 2^(2 k) + 1 is prime exactly if it divides 3^(2^(2 k - 1)) + 1 | 377 |
| `primes/lucas_test` | Lucas's primality test: n is prime if a^(n - 1) is 1 modulo n, and a^((n - 1) / p) isn't for any prime p that divides n - 1 | 373 |
| `primes/spread` | a prime of any number of bits; for any q a prime p with q dividing p - 1, so that a^((p - 1) / q) to the power q is 1 modulo p; the product of the primes up to n divides that up to n + k | 79 |
| `primes/certificates` | certificates of primality (Pratt): a program that takes a number a and a list of primes, and what it gives is always a prime | 160 |
| `primes/has_certificate` | every odd prime has a certificate: a primitive root, and the primes whose product is p - 1 | 313 |
| `primes/counting` | the number of primes up to n: if it is k, (k + 1)! is at most their product and less than 4^n. Chebyshev's lower bound, 2^n is at most (n + 1) n^k, is granted | 196 |
| `primes/reciprocals` | the sum of 1/p over the primes up to n grows without bound: for every c there is a number from which on it is at least c | 123 |
| `primes/in_real_numbers` | the same two with fractions and logarithms, as the books write them: 1 + the sum of 1/p gets above every number, and n log 2 + log n is at most log(n + 1) + (pi(n) + 1) log n | 128 |
| `primes/limits` | the sum of 1/p has no bound, said as a limit: 1/(1 + the sum up to n) goes to 0 | 39 |
| `primes/sieve` | what is left of the numbers 1 to P when the multiples of every prime up to n are crossed out, for the product P of these primes | 136 |
| `primes/mertens` | the sum of 1/p grows like log log n: where it gets to a number c, and at most one number in log n is left by the sieve | 304 |
| `lenses/laws` | reading a part of a whole, and replacing it: what follows from three laws | 30 |
| `lenses/fitted` | lenses that give back what was put, cut to size, and running a program on the part | 38 |
| `lenses/inside` | a lens inside a lens is a lens | 45 |
| `lenses/apart` | two lenses that are apart: neither changes what the other reads, and together they are one lens | 95 |
| `lenses/pairs` | the two halves of a pair are lenses, and they are apart | 37 |
| `numbers/sizes` | numbers cut to N bits, for any N, with a sign and without. Two's complement is a definition here, and its laws are theorems about remainders | 127 |
| `numbers/order` | "is x below y", found by counting up to y: no number is below itself, each is below the next, and x + 1 is below y + 1 if x is below y | 145 |
| `numbers/division` | three laws about remainders, from known theorems about whole numbers | 23 |
| `numbers/reals` | the real numbers, with fractions, exp and log. That they exist is granted, and their laws as a field come from `core/fields` | 180 |
| `numbers/limits` | limits of sequences of real numbers, as one equation: a sequence has one limit only, the limit of a sum is the sum of the limits, and 1/n goes to 0 | 527 |
| `numbers/limits_of_products` | the limit of a product is the product of the limits | 374 |
| `numbers/series` | sums of series of real numbers, as limits: each limit gives a sum, and 1/(1 2) + 1/(2 3) + 1/(3 4) + ... is 1 | 336 |
| `numbers/series_of_squares` | 1/4 + 1/9 + 1/16 + ... has a sum, and it is at most 1 | 215 |
| `numbers/finite_sums` | finite sums F(1) + ... + F(n): split in two, equal or smaller term by term, sizes and distances, and terms left out by a condition | 453 |
| `numbers/finite_products` | the same for products of real numbers, and the product of exp(F(n)) is exp of the sum | 375 |
| `numbers/digits` | the rule from school: a number and the sum of its digits leave the same rest divided by 3 or 9. For any number of digits, in any base b, and any d that divides b - 1 | 119 |
| `numbers/cuts` | 175 rules of byssus about numbers cut to 8, 16, 32 and 64 bits, from `numbers/sizes` and four laws about "and" of bits, from which "or" and "exclusive or" are defined | 531 |
| `lenses/processor` | memory, registers and arrays of byssus are lenses: 50 of its rules follow | 173 |
| `worlds/steps` | a wire that carries a state through a program: one step after another, with something beside it, and programs that don't touch the state | 16 |
| `worlds/looks` | steps that only look: they can change order, be done once instead of twice, or be left out | 10 |
| `worlds/through` | a step on a part of the state is a step on the whole | 26 |
| `worlds/inside` | going into a part of a part is going in once | 3 |
| `worlds/apart` | steps on two parts that are apart can change order, and neither sees the other, whatever programs they are | 43 |
| `worlds/imitates` | a world that gives the same answers as another can take its place | 23 |
| `worlds/printing` | what was printed only grows at its end, and what was there before changes nothing | 19 |
| `worlds/files` | saving and loading, if files are lenses that give back what was put | 27 |
| `worlds/talk` | a program and the world in turns: a small world that a larger one imitates can stand for it | 8 |
| `logic/choices` | choices behind choices, for proofs where a condition is known further out | 25 |
| `polynomials/shapes` | what a value is made of, as a polynomial: 1 + X, 1 + A x X, A + X x X. One grammar for the shapes, doing a function at every place, and asking a claim at every place | 441 |
| `polynomials/data` | one induction and one recursion for data of any shape. A function after a recursion is one recursion, two recursions are one, and a step that sees the whole value needs no recursion of its own | 177 |
| `polynomials/operations` | putting a couple together with an operation, as a function | 6 |
| `polynomials/lists` | lists: append, folds with any operation, doing a function to every item | 152 |
| `algebra/lists` | lists as loops: folds from both ends, turning round, keeping some items, counting, and what one text does to another. One law is assumed: the start of a recursion may come in with its input | 410 |
| `polynomials/numbers` | whole numbers as data: adding, and doing something in N rounds | 80 |
| `polynomials/sequences` | sequences, and loops with any program in them, as a case of numbers; their induction is a theorem | 156 |
| `polynomials/trees` | trees: a fold in the order of the forks is the fold of the list of leaves, and with a commutative operation the mirrored tree gives the same | 99 |
| `polynomials/maps` | maps between polynomials: lenses are some of them. Machines side by side run as each alone, and a machine that imitates another in each step does in every run | 123 |
| `polynomials/wired` | machines wired together: what one shows is the input of the next, feedback, and a wired pair does what the first does alone and then the second on what it showed. Machines that agree step by step give the same answers | 96 |
| `polynomials/anything` | "for every value" and "there is a value" as values, so that an induction on a number can speak of every list at once. One law, Hilbert's epsilon | 46 |
| `polynomials/texts` | what comes of running any program of byssus, also one that never ends, on the texts and pairs of `core/programs` | 32 |
| `algebra/programs` | byssus's own `list.turn`, `join`, `size`, `map`, `keep`, `fold`, `each`, `add`, `skip`, `at` and `take`, made from `list.chyp` by `tools/texts.py`: they end on every list and give what the folds of `algebra/lists` give. What `take` gives and what `skip` leaves are the whole list | 861 |
| `algebra/terms` | byssus's programs that go down a term, `term.count`, `least`, `look`, `apply`, `occurs`, `lower` and `fresh`, made from `unify.chyp` by `tools/texts.py`: they end on every term and give a fold of the tree. With two theorems for any program of that form | 345 |
| `algebra/merging` | byssus's own `list.merge`, made from `list.chyp` by `tools/texts.py`: for any program that says which item comes first and always ends, it ends on any two lists, and no item is lost or doubled | 574 |
| `algebra/halves` | a whole number in two halves, and taking away | 143 |
| `algebra/every` | induction for a claim about a number, or a list, and any value at once. Nothing is assumed | 251 |
| `algebra/order` | lists in order, for any relation: `list.merge` keeps them in order, and if the relation goes through (is transitive), each item may stand before every later one | 800 |
| `algebra/sorting` | byssus's own `list.sort`, made from `list.chyp` by `tools/texts.py`: for any program that says which item comes first and always ends, it ends on every list, no item is lost or doubled, and the result is in order. One induction on halves gives all three | 932 |
| `algebra/powers` | byssus's `power` (`examples/basics/power.chyp`), by repeated squaring: on every whole number N and any X it ends and gives X multiplied N times. All that is asked of multiplying is that it is associative | 372 |
| `categories/initial` | folds in any category: the only arrow from an initial algebra. Lambek's lemma | 185 |
| `categories/variable` | C[x]: an arrow with a variable is an arrow without it after the pair of x and its input, so no program needs a name for its input | 77 |
| `categories/names` | programs with any number of names are programs without: reading names in an environment is one arrow after it. Terms put for names, and that there is only one way to put a value for x | 177 |
| `computability/truths`, `computability/halting`, `computability/rice` | no program tells which programs end (Turing), nor any other thing about what programs do (Rice) | 130 |
| `computability/substitutions` | a program for substitutions does what composing them does | 134 |
| `categories/terms`, `categories/arrows`, `categories/terms_are_arrows`, `categories/arrows_are_terms`, `categories/there_and_back_terms`, `categories/there_and_back_arrows` | see Categories below | 224 |
| `languages/two` | any two programming languages are isomorphic, if each can be translated into the other and the original can be read back | 91 |
| `languages/third` | languages that are translated into one in the middle are translated into each other | 17 |
| `languages/specializers` | a specializer for one language gives one for every language | 20 |

In `languages/` a language is a value on a wire, so one theorem holds for all of them, and Chyp, Python or an assembly are values that can be put there. It is
section 8.3.3 of "Programs as Diagrams". Given are two translations that keep the original inside, that every program ends, and that walking back from
translation to original ends too. Whether a real translator does this is another question, which these files don't answer.
`tests/test_languages.py` tries axioms and theorems on three small languages.

### Fourteen standard facts

General facts that the public Lean proof [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) uses. None of them rests on that proof. `tests/test_standard.py` has each law on real examples, and laws that are false on purpose. What is granted is named in each `given.chyp`.

| Theory | What it is about | Steps |
|---|---|---|
| `standard/group_inverse` | the group inverse is unique: if m v = e, e v = v and e m = m, then m alone gives e and v | 212 |
| `standard/cayley` | the Cayley relation: if Y* (1 + m Y) = -Y for a real m, then 1 + m Y is unitary | 87 |
| `standard/distance` | the distance from a positive definite function: \|w(a) - w(b)\|^2 = 2 (k(1) - Re k(a^-1 b)) | 59 |
| `standard/denominators` | denominators travel with maps of two variables | 71 |
| `standard/coset_sum` | the vectors with z_i = 1 count the cosets in a Hecke operator | 114 |
| `standard/spikes` | a sum with one place that counts | 45 |
| `standard/shifts` | the product of two weighted shifts is the shift by the sum | 100 |
| `standard/columns` | boxes of columns, counted at a level, are the columns above it | 16 |
| `standard/locally_constant` | a locally constant function on a prime spectrum comes from exactly one element of the ring | 60 |
| `standard/kernels` | the sizes of kernels, and the indices of images, multiply | 9 |
| `standard/positive_rationals` | a homomorphism that sends every prime to 1 sends every positive rational to 1 | 92 |
| `standard/inverse_trace` | tr(A^-1) c_0 = -c_1 for the characteristic polynomial c_0 + c_1 X + ... | 24 |
| `standard/distinct_powers` | if x^(n!) is not 1, then 1, x, ..., x^(n - 1) are distinct | 160 |
| `standard/euler_by_degree` | (n + 1) P_(n + 1) is the sum of X_j (d_j P)_n | 14 |
| `standard/linear_factors` | the value of a product of factors X - f(i) | 44 |

The theorems about sets are short because the work is in theories that are not about sets. In `relations/inside` the notion is an adjunction
(`inside_use` and `inside_make`): before it, the prover did not find in 40 seconds that "is a subset of" is transitive; with it, 10 steps.

`computability/substitutions` was the opposite: 4,215 steps, because each induction started from the bottom. With one theorem about trees, `by_halves`, for any claim, it has 143.

## The core

`core/` has the definitions that the rest of algebra starts from, each one once. An operation is a value on a wire: `with(K, X, Y)` puts X and Y together with K, and
K is any associative operation. So one theorem holds for sums, products, "or", composition and joining texts. A theory about one of them says which it is and
assumes nothing: in `algebra/group`, `numbers` is any ring, `adding` is `sum.of(numbers)`, and `add` is `with(adding, X, Y)`. The laws of sums are theorems there.

What is known of an operation is said by a box in front of it: `full(K)` is any operation with a unit, `grouped(K)` any group. The head of each file says what
such a box gives for a K that isn't one, so that no law is false, and `tests/test_core.py` tries all of them on 13 operations, 10 rings, 4 lattices, 9 maps,
2 more categories, 13 functors, 6 orders and 4 adjunctions with 16 elements, among them some that are none, on purpose. A law is added when a proof needs it.

`core/categories` has a law with a condition: a functor keeps F and then G if G starts where F ends. Without the condition it is false, and the test shows it.

`core/functions` reads a value as a function in some way V, `value.at(V, F, X)`, because one value may be read in more than one: a sequence at a number, an array at a place. Its head names a law that must
not be added, that every operation goes value by value: with it all values would be the same. Sequences and arrays are tables, read with
`entry.at`, and there is no "one after another" for them: a sequence that is a value in a sequence could then be read at itself, and from Cantor's diagonal all values would
be the same. `tools/what_kind.py` says what kind of thing each wire of these theories carries (a number, a sequence, an operation, a map ...) and that every step of every
proof keeps the kinds, so no proof rests on a sequence that is read at itself.

The definitions follow those of mathlib (Apache 2.0). Which ones come first was read from a published graph of what depends on what in mathlib:
X. Li et al., The Network Structure of Mathlib, arXiv 2604.24797, for mathlib of 2 February 2026. In its ranking by PageRank (table 18) the first are categories, then orders.

Four theories say themselves what they assume, because they are about axioms: `logic/boolean` (Huntington), `algebra/groups`, `algebra/eckmann_hilton` (a unit on one side, or no associative law) and `order/absorption`.

## Sets as maps

`etcs/` is Lawvere's Elementary Theory of the Category of Sets (1964): sets and maps, with composition, and no "is a member of". An element of A is a map from the one-element set to A.
`etcs/axioms` states his eight axioms. Limits, the first, are `core/limits` for sets, and the same laws again for sets with the arrows turned around, so sums cost nothing new. Proved from them:

- Cantor's theorem (`etcs/cantor`): no table of yes and no with a row for each element of A has every row. It is `core/fixed_points` with "exchange yes and no", which leaves neither as it is.
- Peano's axioms (`etcs/numbers`, `etcs/induction`), and for sums (`etcs/adding`, `etcs/commuting`) a + b = b + a and (a + b) + c = a + (b + c).
- A subset for each map to {yes, no}, and extensionality for them (`etcs/subsets`). Every map has a name in the set of maps, the name tells the map (`etcs/power`), and every element of that set is a name (`etcs/names`).
- Every one-to-one map is a subset (`etcs/images`): for a map f from a set with an element, `image(f)` is a map to {yes, no} that says yes for the elements that f reaches, and for no others.
  This needs the axiom of choice. What "one to one" means is an equation between two parts of f (`etcs/one_to_one`), and if it holds, f and then back changes nothing, so each element of the image comes from one element.
- Two sets with a one-to-one map each way have the same size (`etcs/same_size`): Cantor and Bernstein's theorem is granted (`granted/cantor_bernstein`), not proved here.

For a map from the empty set the image isn't stated. An equation can't say that two values differ, so "yes is not no" is
"if they were, all values would be one", and a world with one value satisfies the axioms. `tests/test_etcs.py` tries every law on finite sets and on sequences, and finds 8 wrong boxes and a law that was false at first.

## Unification

`unification/` proves what a program does, `unify`, the one that byssus comes with. For all terms a, b and all substitutions theta, with m = unify(a, b):

- theta solves m exactly when theta(a) = theta(b), and if there is no answer, no theta makes a and b equal (`unify_solutions`, `unify_no_all`)
- m(a) = m(b), and filling in m twice is filling it in once (`unify_solves_all`, `unify_twice_all`)
- if theta(a) = theta(b), then theta(m(u)) = theta(u) for all u: m is the most general (`unify_general_all`)
- so m is the coequalizer of a and b, said term by term (`unify_coequalizer_all`)

| | What it is about | Steps |
|---|---|---|
| `unification/basics` | choices and equality: what follows from "a choice can be made before a program runs or after" and "if x = y, one can stand for the other" | 178 |
| `unification/texts` | a program that is written as text, and running it: the ways to build one, and which programs it may call | 62 |
| `unification/running` | the programs that call themselves are made with one text, `text.rec`. They are what the case study says, and running the text of each part does what the part does | 259 |
| `unification/quotes` | the same for the programs that only the proofs run | 11 |
| `unification/trees` | one induction for any claim about all terms, `by_halves`, with the claim as the text of a program | 48 |
| `unification/halves` | the same induction when the rest changes on the way down | 23 |
| `unification/turns` | the copies of a wire may come in any order: the moves that several theories use | 67 |
| `unification/ends` | the programs below end, if the 10 that call themselves do | 9 |
| `unification/choices` | choices inside choices: a condition that is known may be asked again, and conditions may change places | 19 |
| `unification/guards` | a condition that was asked further out can be left out further in | 10 |
| `unification/filling` | what the programs do on pairs, variables and constants | 186 |
| `unification/substitutions` | filling in keeps a list of bindings one, and what is solved in it stays solved | 78 |
| `unification/variables` | which variables a term has, and how many | 126 |
| `unification/loop` | the rounds of the program: theta solves what comes out of any number of rounds exactly when it solves what went in, and one round more than there are variables is enough | 755 |
| `unification/answer` | the theorems above, about `unify` itself | 178 |
| `unification/robinson` | the answer of `unify` and the one of Robinson's theorem, which is granted, go through each other | 91 |
| `rewriting/table`, `rewriting/meet`, `rewriting/answer` | the 11 rules by which terms of Martin-Löf's type theory are evaluated give one result, in whatever order they are used. No left side overlaps another, and that this is enough is granted | 600 |
| `rewriting/typed`, `rewriting/ends` | every typed program of our lambda calculus ends if it doesn't use `fix`, with one result, whatever is done first: functions, pairs, sums, numbers and lists. Its 19 rules are data, and each is checked to call its function only on something smaller. That this is enough is granted. That our evaluator follows the 19 rules is tested, not proved | 339 |

The textbook part is granted and not proved here: what the first difference says about the solutions (`granted/first_difference`), how two substitutions make one, the occurs check, and that
filling in uses a variable up. Proved here is that our program does it right: the rounds, when they stop, and the answer.

Read `unification/program.chyp` and `unification/answer/says.chyp`. A first proof had 204 MB, and this one has 2.8. Four things made it short: two inductions over the
rounds, for what solves the answer and for the answer itself; using a fact only where its conditions are known;
proving a step about bits and numbers alone, before the terms are filled in; and letting whole blocks of copies change places instead of two neighbours at a time (`tools/shorten.py` does that to any proof).

What to judge here is in three files, and `tools/check.py unification.answer --rules` lists it.
- `unification/machine.chyp`: the boxes that compute. Their values can be copied and erased, and there are a few laws about choices, equality, pairs and whole numbers, and two inductions.
  A choice may stand before a run or after it, also when one of its two runs would not end. That is so only because a program here can call nothing but named programs that end.
- `unification/texts/calls.chyp`: those programs, one rule each: calling it is running it. Were that so for any program, x = y would follow (`tests/contradictions/liar.chyp`), so no theory may
  import both `unification/machine` and `core/programs`, where a program can run any program.
- `unification/texts/given.chyp`: how programs are written as text. There are 15 ways to build a text (one after the other, side by side, always the same value, a program that calls itself, and
  one for each box that computes), and for each one the rules say what running it does, and that it can be copied and erased. All programs are made of them. A program that calls itself is
  `text.rec` of a program that gets, in front of its input, the text to call again. So `unification/program.chyp` has definitions only, and nothing in it speaks of itself. The equations of the
  case study, where each program does speak of itself, are the theorems `p_is` of `unification/running`.
- `unification/ends/given.chyp`: that a program ends is assumed for those that call themselves, on a part of what came in or on one round less, one rule each. For the others that the proofs need
  it is proved. Equations can't prove it for those, because they also hold where both sides run for ever.

`computability/substitutions` uses `unify_general_all` from there.

The same proof, about the programs of byssus as they are, is in `unify/` of byssus-proofs, a download beside each release. There the text of a program is a box, and what running it does is assumed.
About 16,200 of those steps argue about solutions, one round after the other. `relations/most_general` is that argument for all relations,
in 5 steps on top of `relations/solutions`. The other 22,600 are about what the program does.
`relations/loops` has the induction over the rounds, once for all loops: `loop_kept`. `relations/slide` has another one, for two ways to do the same rounds: `slide_on` and `slide_back`.

`programs/invariants` says it for programs: if no round changes what is a solution, the solutions of the answer are those of the question.

`terms/` proves it for unification: before and after any number of rounds, the solutions are the same. Two ideas make it short. Filling in a variable is variable elimination,
a known theorem of Martelli and Montanari, which is granted (`granted/elimination`). And the first
difference is found by going down only, so what solves an equation solves it too.

The three theories in `terms/` have 372 steps, and rest on that theorem. They say less than `unification/`: not when to stop, not that two different constants or a variable inside its
own value have no solution, and nothing about the text of one program.

## Programs that call themselves

`relations/tree_induction` is for programs that do the same on both halves of a pair and put the answers together, like a fold over a tree. If a
claim holds of one step, given that it holds of the halves, it holds of all that the program gives. One rule is on trust for this: going down
from a pair to its halves ends (`ground`). The theorem is about the boxes `leaf`, `node`, `go` and `claim`, and Chyp can't put others in their
place, so a proof about another program repeats its last 8 theorems. The steps below it, in `relations/trees`, are for all relations.

## Lenses

A lens reads one part of a whole, `get(L, S)`, and replaces it, `put(L, A, S)`. The textbook has three laws, and two of them are false for a real machine. A
byte of memory gives back only 8 bits of what was put there, and an array gives back 0 for a place that it doesn't have. And putting back what is there can change
a value that is not in the usual form. So `lenses/laws` asks for less:

    put_last     : put(L, B, put(L, A, S)) = put(L, B, S)                      of two puts, the last one counts
    clean_reads  : get(L, put(L, get(L, S), S)) = get(L, S)                    putting back what is there doesn't change what is read
    put_is_clean : put(L, get(L, T), T) = T, for T = put(L, A, S)              and it changes nothing at all after a put

What is read back after a put is `cut(L, A, S)`, and putting back what is there is `clean(L, S)`: definitions, not laws. The theorem that does the work is
`put_cut`: putting a value, or that value cut, is the same. For memory it says that a store of one byte sees only 8 bits.

L is a wire, so a theorem holds for all lenses at once. The price: the rules of byssus speak of `peek` and `poke`, so `lenses/processor` first says which lens each
of them is. That, and what a cut is for each lens, is on trust: 20 rules. `tests/test_byssus.py` tries them, and the laws, on random memories, registers and
arrays, and compares the theorems with the rules of byssus. It does the same for the laws of `numbers/sizes` and `numbers/cuts`, and `tests/test_machine.py` for those of `unification/machine.chyp`. Tested, not proved. byssus itself
still has these rules on trust, one by one: its optimizer reads them there.

That a load doesn't see a store at another place is `get_past`, for lenses that are known to be apart. The rule of byssus, `peek_past`, asks if the two places
overlap, and is not proved here.

## Worlds

A program that reads and writes hands on the world: a wire with its memory, what it printed, and all else that it can change. `worlds/` is about such a wire. A
step is a program from (state, input) to (next state, output), and what is said holds for all steps at once, because a step is a wire too. It is a function in the sense of
`polynomials/shapes`, from a couple to a couple, and a lens is a map between polynomials: two functions, what is read and what is put. So what `through`, `look`, `say` and the others do is proved, and not assumed:

- **A step on a part** is a step on the whole: `through(L, P)`, for any lens L. Going in and out between two steps changes nothing (`through_after`).
- **Two parts that are apart** (`steps_turn`, `others_stay`, `others_unseen`): the steps can change order, and neither changes what the other one has.
- **A step that only looks** can be left out, moved, or done once instead of twice (`worlds/looks`).
- **One world for another** (`worlds/imitates`, `worlds/talk`): if each step of a large world looks like a step of a small one, a program that talks to them gets the same answer in every round. Tests with a small world rest on this.

What it doesn't prove is that Linux keeps `worlds/files`: that a file gives back what was saved there, that two names are two files, and that nobody else writes to it. For a function of
a C library one assumption is enough, that it is a step through one part: the rest is `worlds/apart`, which asks nothing about what the function does there.

Every step has an answer here, so a program that never ends is no step (`drop.value`). `tests/test_worlds.py` tries the axioms and theorems on random Python functions with
states of three kinds, and shows that the laws of `worlds/apart` are false for one part under two names, and those of `worlds/looks` for a step that reads the next line.

## Shapes and variables

"Polynomial" has two meanings here, and both have theories.

**Polynomial functors** (`polynomials/`). A shape such as 1 + A x X says what a value is made of and where the smaller values stand in it. `polynomials/data` has one
recursion and one induction for all shapes, so a new kind of data is one definition: `list`, `number` and `tree` assume nothing about lists, numbers or trees. A theorem about a recursion is one step,
at any value, and `rec_fuse`. What it asks for is assumed once: `induct`, `rec_open`, `open_node`, and in `polynomials/shapes` what a shape does with a function and with a claim.
That lifting keeps composition, and that it knows a function only by its values, are theorems, by one induction over how a shape is written (`shape_induct`). Small programs are put together from a few functions
(`composed`, `pairing`, `gives`, the parts of a couple), so what they do needs no law.

**Sequences and loops** (`polynomials/sequences`) are the case of numbers. `algebra/folds` and `arrays/loops` rest on `core/recursion` instead, which says the same for a loop over any program. That a loop starts with its first value, what its next value is, and that whatever follows
the loop is the loop (`only_loop`, `only_fold`) are theorems here. Two laws are assumed: what the sequence of a function's values is, and that a sequence is known by its values.
A sequence reads any value as a number, so a law about `at` or `does` must hold for a last input that is no number.

`granted/induction` and `unification/machine` have inductions of their own still.

A place may depend on its shape in the books, as the inputs of a machine may depend on what it shows. A wire has no types, so `polynomials/maps` gives an answer for every input.

**Adding a variable** (`categories/variable`). An arrow that uses x is an arrow from the pair of x and its input. This is why Chyp needs no names for wires. It copies x and throws it away: without
copying, x can't be taken out in this way.

**Programs of byssus** (`algebra/programs`, `terms`, `merging`, `sorting`, `powers`). The texts of the programs are read from the files of byssus, and what is proved is about those texts: that `list.map`, `list.sort` and the others end on
every list, and what they give. `list.sort` sorts: no item is lost or doubled (`sort_items`), and if the program that compares goes with a relation, the result is in order for it (`sort_ordered`, `sort_far`). Each box that the texts use
has one law that says what it gives, and those laws are assumed. Numbers have no upper end here, and byssus's words have 64 bits. That a compiled program does what its text says is not proved here.

## Primes

"x divides y" is the equation gcd(x, y) = x, on the numbers 1, 2, 3 ... Then divisibility needs no "if": the laws of gcd, lcm and products are those of min, max and + for the exponents of primes (`granted/exponents`).
A prime is `factor(N)`, the smallest prime that divides N. Every prime p is factor(p), so a theorem about factor(N) is one about all primes. That a number has a prime factor is
assumed.

Unique factorization is granted, as "two numbers with the same part at every prime are the same". `where(x, y)` is a prime at which x and y differ, if there is one, so "for all primes" is one
equation, about that prime. `primes/factorization` has what follows.

These laws are about 1, 2, 3 ... and many fail for 0, as x y / y = x does. So the boxes for them have their own names: `product`, `plus`, `one`, `power`, `remainder`. `mul`, `add`, `mod`, `n_1` are for whole
numbers with 0 and below. `numbers/whole` puts the two together: `whole(x)` is the number x as a whole number, `mul(whole(x), whole(y))` is `whole(product(x, y))`, and so on. That way `primes/lucas_lehmer`
takes the known theorem about whole numbers and says that 2^p - 1 is a prime in our sense, and that it gives a perfect number.

None of these numbers is a machine word: there is no largest one. On words of 3 bits, 35 of the 87 laws about gcd, primes and powers that were tried are false without any 0, because a product is cut. The Lucas-Lehmer
test with products cut to 64 bits and the remainder of x86's `idiv` calls 2^35 - 1 prime, and 11 more up to p = 59 (`test_lucas_lehmer_on_a_machine`). So a program on words has to stop where a product doesn't fit,
as byssus's compiled programs do, or prove that all of them fit.

Induction over 1, 2, 3 ... needs no rule for each claim: `numbers/induction` has it for any function F, where `last(F, v)` is the one place at which the step has to be known. So x divides x^y, and
the gcd of 2^a - 1 and 2^b - 1 follows from Bezout's identity, which is granted. Fermat's little theorem follows from Euler's (`granted/totient`), and from Fermat's that x^p + y^p is (x + y)^p modulo p.

`primes/rsa` follows from Euler's theorem at each of the two primes. "A = B modulo n" is said there as gcd(n, A + y) = gcd(n, B + y) for all y, which needs no numbers below 0. That e and p q don't give
away d is not said: nobody has proved it.

`primes/proth` has Proth's test: if n = 2^e k + 1 with k < 2^e, and n divides a^((n - 1) / 2) + 1 for some a, then n is prime. Only Pocklington's criterion is granted. What it asks for follows: the square of
-1 is 1, so a^(n - 1) is 1; k < 2^e says that n <= (2^e)^2; and 2 is the only prime that divides 2^e, while n is odd, so a^((n - 1) / 2) - 1, which is -2, has no factor in common with n. That 2 is prime is
proved too. Pocklington speaks of every prime that divides a number: `bad(a, q, r)` leads to one that fails, if there is one.
`primes/proth_test` says it with the boxes of a program, `lt`, `is_prime` and `power_mod`, where `power_mod(a, x, n)` is a^x mod n by definition.

`primes/perfect` proves the theorem of Euclid and Euler from four known facts about the sum of the divisors. Euler's half has two theorems: if 2^k m is perfect, with k > 0 and m odd, then
m = 2^(k + 1) - 1 (`euler_form`), and that number is prime (`euler_prime`). Whether there is an odd perfect number is not known.

Where an "if" is needed, `when(x, y, z, w)` asks if x and y are the same: `when(x, y, z, w) = w` says that z = w holds if x = y does.

`primes/primitive_sets` has the core of problem 1196. A walk goes down through the divisors of a number, and meets a set of which none divides another at most once. The weight nu is
not changed by the steps, and 1 arrives at the end, so the sum of nu over the set is at most 1 (`primitive_flow`). `erdos_1196` says it for 1/(n log n) and the numbers from x on, with a bound
1 + e for any e above 0: `far(e)` is a number from which on it holds. That is how a limit is said here, with one box for the "there is". So problem 1196 is said whole, and it rests on three granted facts
from the paper that solved it, among them the limit of n log(n) nu(n). The paper also says how fast the bound goes to 1, which is not here.

`tests/test_primes.py` tries these laws on numbers and on tables with exact weights, and the granted ones about zeta by computing the integrals.

## Categories

`categories/` is from the lambda calculus: terms with beta and eta, and arrows with products and functions, each satisfy the laws of the other, and
going there and back loses nothing (Curry, Howard and Lambek). The laws of terms follow Abadi, Cardelli, Curien and Lévy (1991), those of arrows
Lambek and Scott. There is one object, so no types, and no law for the unit type. The induction over whole terms is done by hand; only its cases are theorems.

## Programs

Induction is an equation here: `star(inside(X, X)) = inside(X, X)`. No rule with a program inside is needed, and no "if ... then".

`programs/halting` and `sets/russell` are the same theorem, `relations/diagonal`, once for "ends on" and once for "is a member of".
`programs/compose` rests on known theorems for three rules (`granted/program_operations`): do p and then q, do both, and fix the first input of p. With them and programs for the two halves of
a pair and for `pev`, `programs/recursion` proves Kleene's recursion theorem: for every program `goal` there is a program that does what `goal`
does on the pair of that program and the input. The tests run these rules on programs. One of them makes a program that gives its own text, and
another a factorial that calls itself through its text.

`programs/loops` adds two more, also granted (`granted/program_control`): a choice, and a program that repeats its body until the body says stop.

`programs/run` assumes one thing about running a program: it gives one value at most. `relations/pairs` assumes that all things have a pair, so
its world is infinite; `tests/test_check.py` runs it on 4 programs, 4 inputs and their pairs, for theorems where that is enough.

## One computer, two languages

`computer/laws` assumes nine laws about copying, pairs, `run` and `pev`, and that the computations a theorem names have programs, as chapter 2 of "Programs as Diagrams" does. It doesn't assume that a run
gives one answer. Programs of byssus are one case: `computability/truths` has the nine laws. Lists of clauses are another: `computer/clauses` proves them. `tests/test_computer.py` compares the laws
with both, box by box. That a theorem holds for a case because the laws do is an argument about Chyp, not a proof in it.

For clauses a wire is a thing, a box a relation, copying is `split` and erasing `stop`, and a program is a list of clauses written as data. What is assumed there: the laws of relations
(`granted/spiders`), what `prove`, `all`, `in`, `inst` and `at` are, one or two rules for each, and that a clause with a new name doesn't change the others.

**The evaluator, on its own text.** `computer/own_text` has the evaluator as eleven clauses, written as data, and `computer/evaluator` proves that this list, asked through the evaluator, does what the evaluator does.
That is an induction over derivations, once in each direction. The induction itself is a known theorem: what follows from clauses is the least that obeys them (`granted/least_model`, van Emden and Kowalski, 1976).
Everything that it needs to know about our eleven clauses is proved in Chyp, from the text: `own.X_holds` says that what the clause X asks for is found by the list, and `right.X` that if the goals of X are true, its head is.

"If a set obeys the clauses, then all that follows is in it" is not an equation. So the theorem is written for a set that has a name on a wire, and for one place: things for the variables of a clause whose goals are in
the set and whose head isn't, if there are any, and else any things whose goals are in the set. If the head is in the set at that place, the set obeys the clause. So Chyp checks all that the theorem asks for, and no
rule on trust speaks of our program. The two sets that get a name are the goals that our list finds (`c.own`) and the goals that are true (`c.true`).

`computer/halting` and `computer/rice` need nothing about the language but the nine laws and that the programs that they name are there. For any h that claims to tell if a program ends, there is one program P that gives
a yes if h says that P doesn't end, and does what the liar does if h says that it does. "Ends" means "has an answer". For Rice, q is supposed to answer always, once, with yes or no, yes for one program and
no for another, and the same for programs that do the same: then yes = no. The last one is not an equation, so it is written for the three pairs of programs that need it, and the theorems `same_P`, `same_yes` and
`same_no` say that they do the same. The test makes the program P for real answers of h and q, as clauses, and runs it. `computability/halting` and `computability/rice` are older, only for byssus, and write the texts out.

The book also asks that the equality of programs can be decided. With clauses that needs a world made from finitely many constants. If there are more constants than a list of clauses names, no list says
"x and y are different": take a proof of that for two constants that it doesn't name, and write the first in place of the second. It is still a proof, now that the first differs from itself.

## Time

`work(P, x)` gives the answer of the program P on x, and the effort. The time is the effort and the size of the answer. There is one rule for each way to build a text (`complexity/steps/given.chyp`): it
costs 1, the size of what comes in, and what its parts cost. So a number that is squared again and again gets no cheaper because "a product is one step": each time takes twice as long as the one before.
This is a count in the pure core. How many instructions of a processor a step takes is not said.

"P runs in polynomial time" has a "there is" and a "for every", which Chyp can't say. Three boxes say it: `quick(M)` is a program that runs in polynomial time, for every M; `pack(P, K)` is the M that gives P, if the
polynomial K is a bound for P; and `late(P, K)` is an x on which P breaks the bound K, if there is one. The theorem `then_quick` says that M and then N is `quick` of something, with the bound K_M(n) + K_N(K_M(n)) + 1.
No separate condition on the size of answers is needed, because the time includes it. This part is about programs with one answer at most, so not about clauses.

`computer/time` proves it for both, from the laws of a computer. A run of clauses may give many answers, one of them quickly and another slowly. So the time belongs to a trace, which is a run written down
(Kleene's normal form: to run is to find a trace and to read the answer from it), and "polynomial time" says that every trace on x is within K(size(x)). What an evaluator adds when it puts two programs
together is a polynomial C of the time of the two, so the bound is S + C(S), where S = K_M(n) + K_N(K_M(n)). For byssus's `text.then`, C is 1. For clauses the evaluator is made of clauses too, and `computer/overhead` proves
C(s) = a + b s (`comp_fast`), where a and b depend on the two programs and not on the input. The time of an answer is there that of its quickest derivation, as for machines that guess: one for each goal that is asked, and one
for each list of goals that ends. `computer/counts` says what "G follows within n" means, for any clauses. That the evaluator needs at most a + price(P) n for that (`finds_fast`) follows from the eleven clauses and the least model. Nothing about its
cost is assumed. `computer/traces` goes from there to
the boxes of `computer/time`: a trace of P on x is (P . (x . y)) for an answer y, and its time is the size of y and the count of its quickest derivation. Then `spent_comp`, `run_trace` and `size_got`, the three laws of `computer/time` about traces,
are theorems, for every w, trace or not. They stay laws there, as that theory speaks of any computer. Its other laws say what its chosen values are (`late`, `stuck`, `sure`).
For a count that also charges for the size of every goal, the factor is only measured. That there is an answer at all is said apart (`then_sure`). With it, this is the notion above for byssus's programs.
Not covered: the time of a search that finds no derivation, or that tries clauses in vain. The time of clauses is here the size of a derivation, not the time that Prolog takes to find it.

`complexity/problems` says what a problem in NP is, by a quick verifier and a bound for the size of a certificate, and what SAT is, for formulas in conjunctive normal form. Then
`granted/cook_levin` (Cook, 1971; Levin, 1973) says that SAT is one of them and that each of them turns into SAT with a quick program. The theorem holds for every count of steps that Turing machines
can follow up to a polynomial, and the other way round. That ours is such a count is argued in the head of that file, and not proved.
`other_hard` is how it is used: to show that a problem is as hard as all of NP, turn SAT into it.

Whether P is NP is not said anywhere, and nothing here rests on it. Nothing here shows that some program can't be quick.

`tests/test_complexity.py` runs programs with a count written in Python and tries every rule. For Cook and Levin it takes 40 random Turing machines with 3 states as verifiers, writes the formula of their runs, and compares
"the formula can be made true" with trying every certificate. That the formula is written in polynomial time by one of our programs is not tested; its size is.

## Sets

Set theory without variables is from Tarski and Givant (1987). `member` is the only box about sets, and everything else is defined from it.
`sets/pairs` doesn't assume Kuratowski's pair itself, but what one needs from it: some p has x as its first and y as its second. That follows from
the usual axiom of pairs. It is written this way because "z is in p exactly if z is x or z is y" is about four things at once, and
an equation between relations follows only three.

`tests/test_check.py` computes both definitions on real finite sets: extensionality and all theorems of that file hold there, and `first` and `second`
find x and y in the pairs of 4 sets. The axiom of pairs itself needs infinitely many sets, so no finite test can confirm it.

## What an equation can say

- **For every x:** yes. A wire that is left open is any x.
- **There is an x:** only by giving the box that makes it.
- **Exactly one x**, as in a universal property: a box that makes it, and an equation that says that any other is the same.
- **If ... then, and there is no:** not between equations about values. Between relations, yes: "R is part of S" is the equation `or(R, S) = S`,
  and "there is no" is about `not` and `all`. That is why sets start from relations here (Tarski and Givant, 1987).
- **For every property**, as in replacement or induction: no. Each use is a rule of its own, and `check.py` lists it.

A theory chooses its own foundation. Here a wire is a value in `algebra/`, `arrays/`, `numbers/`, `lenses/`, `mirror/`, `computer/` and `worlds/`, a program in `computability/`, a program or a language in `languages/`, a term or an arrow in `categories/`, and a relation in `relations/`, `programs/`, `terms/` and `sets/`. Rules of one are
not true in the others, so theories that mix them need a proof that they may.

## Known theorems

A theorem that is proved elsewhere may be used here without its proof, if it says where. Such theorems stand apart, one file each in `granted/`:

```
# Theorem: its name
# Says: the published statement, in its own words
# Here: how the boxes below say that, and what is left out
# Source: the paper or book, with the place in it
# Formal: a proof in another prover, if there is one
# Original: read, through a summary, not read, or none named: what we have read of the original paper or book
# Checked: where the statement was read, and which of the sources nobody has read
# Proof: where our own proof of it is, if we have one
# Kind: proved, or believed
```

`tools/check.py` refuses a file without these lines (only `Formal`, `Proof` and `Original` may be missing). For each theory it says how many theorems rest on which granted theorem, also through the theories below. A conjecture that most
mathematicians believe has the kind `believed`, and then the line says ONLY BELIEVED. There is one: Goldbach's conjecture above 4 * 10^18, and only `primes/goldbach_follows` and `primes/three_primes` rest on it. byssus itself uses no granted theorem, of either kind, to change a program.

A granted theorem speaks of a box of its own, not of ours: that there is a most general unifier doesn't say that our `unify` finds it. That is the theorem to prove.
The exception is a box that is the textbook's definition, written as a program: filling in, the first difference, the variables of a term. For those `tests/test_granted.py` compares the
definition with the program that byssus runs, on random terms.

| Granted | What it validates |
|---|---|
| `granted/division` (known since Euclid, who uses it without stating it). x mod 0 is x, as in Lean, so no law needs a condition | `rem_add`, `rem_mul` and `rem_low`, which `numbers/sizes` uses (`numbers/division`) |
| `granted/sums`, `whole_numbers`, `powers_of_two`, `division`, `extension` | everything in `numbers/division` and `numbers/sizes`, which assume no law of our own any more |
| `granted/if_then_else` (Jackson and Stokes) | the eight laws of `logic/when` |
| `granted/program_operations`, `program_control`, `basic_programs`, `enumeration` | that programs can be put together by a program: 20 laws that `programs/` assumed in our own words |
| `granted/positive_numbers`, `exponents`, `common_divisor`, `induction` | 20 laws that `numbers/divisors`, `primes`, `powers` and `induction` assumed in our own words |
| `granted/enumeration` (after Turing, 1937) | our recursion theorem gives Rogers's, for any program (`programs/fixed_point`) |
| `granted/rogers` (1967), `granted/smn` (Kleene, 1938) | the recursion theorem, without our own way to it (`programs/rogers`) |
| `granted/unification` (Robinson, 1965) | `unify` gives a most general answer (`unification/robinson`) |
| `granted/totient` (Euler) | Fermat's little theorem (`numbers/powers`), and RSA (`primes/rsa`) |
| `granted/wilson` | the test of `primes/wilson` |
| `granted/totient_bound` | Lucas's test (`primes/lucas_test`) |
| `granted/bertrand` (Chebyshev), `granted/dirichlet` (Dirichlet), `granted/primorial` | how primes are spread (`primes/spread`) |
| `granted/primitive_root` (Gauss), `granted/prime_list` | every prime has a certificate (`primes/has_certificate`) |
| `granted/greatest`, `granted/prime_count` (Chebyshev) | "at most" as an equation, and how many primes there are up to n (`primes/counting`) |
| `granted/prime_reciprocals` (Euler) | the sum of 1/p grows without bound (`primes/reciprocals`) |
| `granted/mertens` (1874) | how fast the sum of 1/p grows (`primes/mertens`) |
| `granted/archimedes`, `granted/rising` | limits and sums of series (`numbers/limits`, `numbers/series_of_squares`) |
| `granted/euler_criterion`, `granted/quadratic_reciprocity` (Gauss, 1801) | Pepin's test, the half that says "is not prime" (`primes/residues`) |
| `granted/order`, `granted/prime_power` | the order of a number where -1 is one of its powers (`primes/minus_one`) |
| `granted/bezout` (Bezout, 1779) | gcd(2^a - 1, 2^b - 1) = 2^gcd(a, b) - 1 (`numbers/powers`). Our own proof, from division with remainder, is in `known/` of the proofs download |
| `granted/pocklington` (1914) | Proth's test (`primes/proth`) |
| `granted/square_of_two` | a prime that divides 2^p - 1 is 1 or 7 modulo 8, for an odd p (`primes/mersenne`) |
| `granted/factorization`, `granted/square_part` | divisibility at every prime, and no square is a prime times a square (`primes/factorization`) |
| `granted/lucas_lehmer` (Lucas, 1876; Lehmer) | 2^p - 1 is prime in our sense if it passes (`primes/lucas_lehmer`) |
| `granted/confluence` (Nipkow, 1993; Klop, 1980) | the order of evaluation doesn't matter for the rules of Martin-Löf's type theory (`rewriting/answer`). Our own proof, about programs and for functions only, has 271,514 steps |
| `granted/ending` (Blanqui, 2018) | typed programs without `fix` end (`rewriting/ends`) |
| `granted/sum_of_divisors` | what the even perfect numbers are (`primes/perfect`) |
| `granted/spiders`: relations are a Frobenius algebra (Carboni and Walters, 1987) | the mirror of a relation, and `append` backwards (`mirror/wires`, `mirror/append`), and clauses as programs (`computer/clauses`) |
| `granted/horn_clauses` (Andreka and Nemeti, 1978) | the evaluator of clauses is a list of clauses itself (`computer/clauses`) |
| `granted/cook_levin` (Cook, 1971; Levin, 1973) | a problem that SAT turns into quickly is as hard as all of NP (`complexity/hard`) |
| `granted/least_model` (van Emden and Kowalski, 1976) | the evaluator of clauses is right about its own text, and what it costs (`computer/evaluator`) |
| `granted/maximum`: laws of the greater of two numbers | what the evaluator of clauses costs (`computer/evaluator`) |
| `granted/least_number`: a set of numbers that isn't empty has a least one | the time of the quickest derivation is a number (`computer/traces`) |
| `granted/limited_difference`: laws of the difference that stops at 0 | what is left of a bound (`computer/traces`) |
| `granted/by_cases`: the excluded middle, with Hilbert's epsilon | a law about traces holds for what is no trace too (`computer/traces`) |
| `granted/inductive_semirings` (Ésik and Kuich, 2004) | sums over all ways, for tables of weights (`weights/flows`), so Erdos problem 1196 too |
| `granted/function_of_choice`: f of "if P then x else y" is "if P then f(x) else f(y)" | 17 laws, one for each box, that `numbers/`, `primes/` and `weights/flows` assumed, 16 about arrows for `core/limits` and `etcs/`, 2 for `add` and `mod`, 2 for `order/choice`, and 3 for Chen's count |
| `granted/mangoldt_sum`, `granted/invariant_weight`, `granted/weight_size` (Alexeev and others, 2026) | Erdos problem 1196 (`primes/primitive_sets`) |

The others are there to make proofs shorter:

| Granted | What it shortens |
|---|---|
| `granted/star`: three laws of star (Kozen, 1994, for two of them) | `relations/repeat` and `relations/loops` |
| `granted/exponents`: a number is known by the exponents of its primes, so an equation of gcd, lcm and products holds if it holds for min, max and + | `numbers/divisors` and all above it |
| `granted/polynomials`: polynomials that are equal have equal values | `numbers/powers`, `primes/mersenne` and `primes/perfect` |
| `granted/elimination` (Martelli and Montanari, 1982): a solution of x = t gives the same after x is replaced by t | `terms/rounds` |
| `granted/truth_tables` (Post, 1921): what holds in every row of its truth table can be proved | the theorems about "if" and nothing else, in `unification/` and `computability/substitutions` |
| `granted/presburger` (1929): the same for whole numbers with sums and order | the order of whole numbers in `unification/` |
| `granted/first_difference` (Robinson, 1965) | `unification/loop` |
| `granted/composition`, `no_occurrence`, `occurs_check`, `solved_form`, `fewer_variables`: textbook lemmas about substitutions | `unification/loop`, `unification/answer` |

`truth_tables` and `presburger` are one theorem each, with many rules: a rule for each statement that a proof needs. A test computes all rows of all truth tables, and tries the others on random numbers.

`granted/README.md` lists all of them, with the ones that we have a proof of. `tools/granted.py` writes it.

A shorter proof is not a proof of more: what rests on these is proved up to them. Our longer proofs, without them, are in `known/` of byssus-proofs, a download beside each release.
`tests/test_granted.py` tries each granted theorem on numbers, finite relations, programs and terms, as a wrong copy of a true theorem would prove anything.

`mersenne/` shows what a granted theorem saves. To prove that 2^P - 1 is prime,
`mersenne/trial_P` tries every divisor up to the root, with nothing granted. `mersenne/lucas_P` says the same and does P - 2 rounds of arithmetic, because Lucas and Lehmer's test is granted (`granted/lucas_lehmer`):

| P | steps, nothing granted | steps, one theorem granted |
|---|---|---|
| 3 | 16 | 19 |
| 7 | 16 | 19 |
| 13 | 20 | 19 |
| 31 | 2,549 | 20 |
| 127 | about 10^18, not run | 25 |

One step does 20 rounds. It is a `simp` that unfolds the next round only when the question before it has its answer, and stops at a name for what is left.

The two proofs for 31 are not in the library: `tools/mersenne.py` writes them, and those for other exponents. Both kinds of proof have arithmetic on constants on trust, such as 14 mod 7 = 0, one rule for each fact
(632 for P = 127). Python works them out, and `tests/test_mersenne.py` does it again.

The price is that nobody questions a granted theorem. Without its condition 1 < p this one looks as good, is false for p = 1, and Chyp accepts a proof of 0 = 1 in 29 steps:
`python tools/mersenne.py --root /tmp/wrong wrong` writes it. So copy the conditions, and try a granted theorem on real values, as the test does. And a theorem about a general notion
doesn't say that a program of ours is right: that link still has to be proved.

## How to add a theorem

Write `given.chyp` and `says.chyp`, find the proof in any way, and run `check.py`. `tools/from_twee.py` asks the prover Twee for the proof of
one theorem of `says.chyp` and prints it, with `python tools/from_twee.py TWEE sets/pairs every_first`. It is told the rules that you name behind that, or all. `tools/collapse.py` asks Twee whether all
values are equal by what a theory assumes: run it on every new theory. It can find a contradiction, and can't show that there is none.
`tools/collapse_relations.py` asks the same with the laws about relations too, as first-order logic, and also whether two constants are equal, or a relation holds of everything. And it asks whether an example follows that
is false in the world that we mean (`tests/examples/`): most wrong laws contradict nothing, but they give a wrong example. So write examples for a new theory, true and false ones. `tools/small_worlds.py` looks for a world with a few
things of each kind where all laws of a theory are true. That does show that there is no contradiction. `tools/endless.py` says for which theories this can't be, as each world has endlessly many things.
For the laws about numbers there is a second judge: `tools/in_lean.py` writes each assumed law and granted theorem of `numbers/`, `primes/` and `mersenne/` in Lean, where they are proved with mathlib, real numbers and limits too, apart
from nine results that mathlib doesn't have. So nothing false follows from them, unless Lean has a contradiction itself ([lean/](lean/README.md)). Our library doesn't need Lean. The tests and `collapse.py` read the laws from the Chyp files, as terms (`tools/theories.py`),
so what the tests try on real numbers, sets and programs is what Chyp was given. `tools/split.py` makes a theory out of one file with everything in it,
`tools/shorten.py` shortens a proof of which most steps only copy and reorder,
and `tools/knit.py` joins neighbouring steps into one `simp`. Where the two sides differ in the order of the copies of some wires, it goes through a diagram with marked copies:
`copy.turned` is `copy ; sw`, and it is also `copy`. One step to such a diagram and one from it put the copies of all wires in another order.

## What is missing

- **Size.** 276 theories and 9,425 theorems, with 34,553 steps and 103 granted theorems. mathlib's page says 301,380 theorems.
- **Axioms of sets.** For sets that are programs: extensionality, regularity, the empty set, pairs, union, infinity, separation, and replacement when a program
  finds y from x. The power set is there with the parts that a program can find. The full one needs somebody outside the programs (`person` in `sets/power`), and
  is there for one level: not the power set of a power set. Full replacement and choice are missing.
- **Fewer rules on trust.** Lean's proofs usually rest on 3 axioms. Here a theory rests on up to 200 rules, as `tools/check.py` counts them, and `mersenne/` on up to 1,021, nearly all of them arithmetic on constants.
- `check.py` starts from zero each time.

## Licence

Copyright 2026 WIDIP LLC, [Apache License 2.0 with LLVM Exceptions](LICENSE).

## Credits

Chyp is by Aleks Kissinger. Most proofs were found by [Twee](https://github.com/nick8325/twee), by Nick Smallbone. Neither is included.
