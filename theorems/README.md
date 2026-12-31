# The theorems of byssus

Like mathlib for Lean: proofs that nobody has to read, on top of general notions that everybody uses. It is pure mathematics, apart from the library that
programs import (`byssus/prelude`), and it needs no byssus, except to test two theories about its boxes: only [Chyp](https://github.com/akissinger/chyp), by Aleks Kissinger, a prover for string diagrams, which judges every step.

    pip install lark
    git clone https://github.com/akissinger/chyp /tmp/chyp && git -C /tmp/chyp checkout 3d2848361e261b07a86daaacf70b2b4b018affcf
    PYTHONPATH=/tmp/chyp python tools/check.py               # all of it, less than 10 minutes on 4 cores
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
| `logic/boolean` | "and", "or", "not", from Huntington's axioms | 108 |
| `logic/copies` | copies whose ends are turned: they put the copies of any wires in another order in two steps. Only proofs use them | 4 |
| `logic/when` | "if x = y, then", for values, as one box with a question | 10 |
| `order/choice` | the larger of two values, for any order: maximum and minimum, also of a sequence | 186 |
| `order/distributive`, `order/absorption` | lattices | 46 |
| `algebra/groups`, `algebra/squares`, `algebra/boolean_rings`, `algebra/bands`, `algebra/eckmann_hilton` | groups from fewer axioms, and four classic theorems about one or two operations | 155 |
| `relations/basics` | relations, from Tarski's axioms | 97 |
| `relations/inside` | "all that is related to x is related to y", for any relation | 130 |
| `relations/single` | relations that give one value at most, made from any relation | 82 |
| `relations/solutions` | where two relations give the same, for any two: solving an equation | 69 |
| `relations/most_general` | solving part of an equation first, and then what is left, gives the most general solution | 2 |
| `relations/repeat` | doing R again and again, with induction as an equation (Pratt, 1990) | 35 |
| `relations/loops` | rounds and a way out: what every round keeps, the loop keeps | 73 |
| `relations/antichains` | sets of which none is reached from another, for any relation: a walk meets one at most once | 156 |
| `relations/until` | a loop with rounds that give one value gives one value | 55 |
| `relations/pairs` | pairs from two projections | 87 |
| `relations/fixed` | constants, and maps made from maps | 74 |
| `relations/graphs` | when two maps give the same | 114 |
| `relations/maps` | `map(X) = X` says that X gives exactly one value. What holds for maps, once for programs, sets and processes | 58 |
| `relations/seen` | from what holds of a pair to a relation between its halves | 43 |
| `relations/trees` | programs that do the same on both halves of a pair: one step | 131 |
| `relations/tree_induction` | induction for them: what one step keeps, the program keeps | 31 |
| `relations/diagonal` | no column of a relation is the set of all x that are not related to themselves | 11 |
| `programs/run` | the relation that a program computes, where programs are data | 22 |
| `programs/values` | programs that are written down are values: a wire can carry them | 22 |
| `programs/compose` | programs made from programs, in three rules | 30 |
| `programs/recursion` | the recursion theorem: a program can use its own text | 26 |
| `programs/fixed_point` | Kleene's second recursion theorem for any program, and Rogers's fixed points, from ours and a granted universal program | 43 |
| `programs/rogers` | the other way round: the recursion theorem from Rogers's and the s-m-n theorem, both granted | 25 |
| `programs/loops` | a choice between two programs, and a program that repeats: it does its rounds and nothing else | 82 |
| `programs/yields` | programs as sets: a program lets out what it gives on any input. Programs for the empty set, a pair and a union | 276 |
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
| `sets/infinity` | a program lets out 0, 1, 2 ..., nothing else, and it is a regular set. So the axiom of infinity | 386 |
| `sets/power` | the set of the parts that a program can find, and no program gives the full power set: that needs an answer from outside | 420 |
| `sets/pairs` | axiom: all x and y have an ordered pair. First and second give one value | 17 |
| `algebra/group`, `algebra/halving` | values that can be added, and that have a half | 40 |
| `algebra/folds` | folds of any length, with any associative operation. The length is a wire and induction is one equation, so one theorem holds for every length | 110 |
| `bilinear/tensor`, `bilinear/products` | what a list of products computes depends only on its sum in the tensor product, for any product that is linear on both sides | 68 |
| `algebra/scalars`, `algebra/totals` | numbers that multiply values, and sums of 1 to 16 values as one box | 96 |
| `algebra/sums` | sums of any length: the folds with addition, so the laws of `algebra/folds` hold for them | 70 |
| `algebra/additive` | a map that keeps the sum of two values keeps sums of any length. Taking a factor out and turning a double sum around are the same theorem | 40 |
| `matrices/products`, `matrices/three` | (A B) C = A (B C), for matrices of any size over any ring | 52 |
| `arrays/cells` | arrays with any number of axes: a value at each place, where a place is one wire. Broadcast, slices and all reshaping are one notion, a change of places | 99 |
| `arrays/ranks` | rank, as in APL and J: a map done along some axes. It is a functor, and a rank inside a rank is one rank | 121 |
| `arrays/numbered` | the number of axes as a number: ranks add up, and N + 1 axes are a loop over the first with N axes inside | 70 |
| `arrays/tensors` | sums over any shape, for any pair of operations like plus and times: the axes of a product of tensors can be added in any order | 259 |
| `arrays/jagged` | rows of any lengths in one long row, at any depth: D loops one inside the other give what one flat loop gives, for any operation with a unit | 65 |
| `arrays/loops` | loops with any program in them. A loop in a loop over rows of any lengths is one loop that keeps nothing of the rows, and with one operation that has a unit it is one flat loop | 43 |
| `matrices/strassen` | Strassen, 1969: two 2×2 matrices with 7 products, also when the entries are matrices | 139 |
| `mersenne/trial_P`, `mersenne/lucas_P` | 2^P - 1 is prime: for P = 3, 7 and 13 by trying every divisor, and for the same and 127 with one granted theorem | 2,229 |
| `numbers/divisors` | gcd and lcm from the laws of gcd and product, and gcd(x, y z) = gcd(x, gcd(x, y) z), which is Euclid's lemma | 116 |
| `numbers/primes` | Euclid's lemma for primes, two primes are apart or the same, and for any number there is a prime that doesn't divide it | 136 |
| `numbers/induction` | induction over 1, 2, 3 ... for any function, as two equations | 30 |
| `numbers/powers` | Fermat's little theorem, and gcd(2^a - 1, 2^b - 1) = 2^gcd(a, b) - 1, by induction | 185 |
| `weights/flows` | tables of weights: a flow that no step changes passes a set that no way meets twice at most once | 145 |
| `primes/primitive_sets` | Erdos problem 1196: sums over sets of numbers of which none divides another | 78 |
| `primes/mersenne` | a prime that divides 2^p - 1 is 2 k p + 1, for an odd prime p, and it is 1 or 7 modulo 8 | 211 |
| `primes/factorization` | what follows from unique factorization, which is granted: x divides y if it does so at every prime, and no square is a prime times a square | 46 |
| `primes/lucas_lehmer` | what the Lucas-Lehmer test finds, which is granted, are primes in the sense of `numbers/primes` | 50 |
| `primes/perfect` | the even perfect numbers are exactly 2^k (2^(k + 1) - 1) with the second factor prime (Euclid and Euler) | 273 |
| `lenses/laws` | reading a part of a whole, and replacing it: what follows from three laws | 30 |
| `lenses/fitted` | lenses that give back what was put, cut to size, and running a program on the part | 28 |
| `lenses/inside` | a lens inside a lens is a lens | 45 |
| `lenses/apart` | two lenses that are apart: neither changes what the other reads, and together they are one lens | 85 |
| `lenses/pairs` | the two halves of a pair are lenses, and they are apart | 27 |
| `numbers/sizes` | numbers cut to N bits, for any N, with a sign and without. Two's complement is a definition here, and its laws are theorems about remainders | 122 |
| `numbers/division` | three laws about remainders that `numbers/sizes` assumes, from division with remainder, which is granted | 100 |
| `numbers/cuts` | 175 rules of byssus about numbers cut to 8, 16, 32 and 64 bits, from `numbers/sizes` and four laws about "and" of bits, from which "or" and "exclusive or" are defined | 531 |
| `lenses/processor` | memory, registers and arrays of byssus are lenses: 50 of its rules follow | 173 |
| `worlds/steps` | a wire that carries a state through a program: one step after another, with something beside it, and programs that don't touch the state | 16 |
| `worlds/looks` | steps that only look: they can change order, be done once instead of twice, or be left out | 10 |
| `worlds/through` | a step on a part of the state is a step on the whole | 26 |
| `worlds/inside` | going into a part of a part is going in once | 3 |
| `worlds/apart` | steps on two parts that are apart can change order, and neither sees the other, whatever programs they are | 43 |
| `worlds/imitates` | a world that gives the same answers as another can take its place | 23 |
| `worlds/printing` | what was printed only grows at its end, and what was there before changes nothing | 6 |
| `worlds/files` | saving and loading, if files are lenses that give back what was put | 27 |
| `worlds/talk` | a program and the world in turns: a small world that a larger one imitates can stand for it | 8 |
| `computability/truths`, `computability/halting`, `computability/rice` | no program tells which programs end (Turing), nor any other thing about what programs do (Rice) | 130 |
| `computability/substitutions` | a program for substitutions does what composing them does | 134 |
| `categories/terms`, `categories/arrows`, `categories/terms_are_arrows`, `categories/arrows_are_terms`, `categories/there_and_back_terms`, `categories/there_and_back_arrows` | see Categories below | 224 |

The theorems about sets are short because the work is in theories that are not about sets. In `relations/inside` the notion is an adjunction
(`inside_use` and `inside_make`): before it, the prover did not find in 40 seconds that "is a subset of" is transitive; with it, 10 steps.

`computability/substitutions` was the opposite: 4,215 steps, because each induction started from the bottom. With one theorem about trees, `by_halves`, for any claim, it has 143.

## Unification

`unification/` proves what a program does, `unify`, the one that byssus comes with. For all terms a, b and all substitutions theta, with m = unify(a, b):

- theta solves m exactly when theta(a) = theta(b), and if there is no answer, no theta makes a and b equal (`unify_solutions`, `unify_no_all`)
- m(a) = m(b), and filling in m twice is filling it in once (`unify_solves_all`, `unify_twice_all`)
- if theta(a) = theta(b), then theta(m(u)) = theta(u) for all u: m is the most general (`unify_general_all`)
- so m is the coequalizer of a and b, said term by term (`unify_coequalizer_all`)

| | What it is about | Steps |
|---|---|---|
| `unification/basics` | choices and equality: what follows from "a choice can be made before a program runs or after" and "if x = y, one can stand for the other" | 177 |
| `unification/texts` | a program that is written as text, and running it: the 14 ways to build one | 67 |
| `unification/running` | the programs that call themselves are made with one text, `text.rec`. They are what the case study says, and running the text of each part does what the part does | 260 |
| `unification/quotes` | the same for the programs that only the proofs run | 19 |
| `unification/trees` | one induction for any claim about all terms, `by_halves`, with the claim as the text of a program | 48 |
| `unification/halves` | the same induction when the rest changes on the way down | 23 |
| `unification/turns` | the copies of a wire may come in any order: the moves that several theories use | 67 |
| `unification/ends` | the programs below end, if the 10 that call themselves do | 9 |
| `unification/choices` | choices inside choices: a condition that is known may be asked again, and conditions may change places | 21 |
| `unification/guards` | a condition that was asked further out can be left out further in | 10 |
| `unification/filling` | what the programs do on pairs, variables and constants | 186 |
| `unification/substitutions` | filling in keeps a list of bindings one, and what is solved in it stays solved | 78 |
| `unification/variables` | which variables a term has, and how many | 126 |
| `unification/loop` | the rounds of the program: theta solves what comes out of any number of rounds exactly when it solves what went in, and one round more than there are variables is enough | 755 |
| `unification/answer` | the theorems above, about `unify` itself | 178 |
| `unification/robinson` | the answer of `unify` and the one of Robinson's theorem, which is granted, go through each other | 293 |

The textbook part is granted and not proved here: what the first difference says about the solutions (`granted/first_difference`), how two substitutions make one, the occurs check, and that
filling in uses a variable up. Proved here is that our program does it right: the rounds, when they stop, and the answer.

Read `unification/program.chyp` and `unification/answer/says.chyp`. A first proof had 204 MB, and this one has 2.8. Four things made it short: two inductions over the
rounds, for what solves the answer and for the answer itself; using a fact only where its conditions are known;
proving a step about bits and numbers alone, before the terms are filled in; and letting whole blocks of copies change places instead of two neighbours at a time (`tools/shorten.py` does that to any proof).

What to judge here is in three files, and `tools/check.py unification.answer --rules` lists it.
- `unification/machine.chyp`: the boxes that compute. Their values can be copied and erased, and there are a few laws about choices, equality, pairs and whole numbers, and two inductions.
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
`relations/loops` has the induction over the rounds, once for all loops: `loop_kept`.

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
step is a program from (state, input) to (next state, output), and what is said holds for all steps at once, because a step is a wire too:

- **A step on a part** is a step on the whole: `through(L, P)`, for any lens L. Going in and out between two steps changes nothing (`through_after`).
- **Two parts that are apart** (`steps_turn`, `others_stay`, `others_unseen`): the steps can change order, and neither changes what the other one has.
- **A step that only looks** can be left out, moved, or done once instead of twice (`worlds/looks`).
- **One world for another** (`worlds/imitates`, `worlds/talk`): if each step of a large world looks like a step of a small one, a program that talks to them gets the same answer in every round. Tests with a small world rest on this.

What it doesn't prove is that Linux keeps `worlds/files`: that a file gives back what was saved there, that two names are two files, and that nobody else writes to it. For a function of
a C library one assumption is enough, that it is a step through one part: the rest is `worlds/apart`, which asks nothing about what the function does there.

Every step has an answer here, so a program that never ends is no step (`drop.do`). `tests/test_worlds.py` tries the axioms and theorems on random Python functions with
states of three kinds, and shows that the laws of `worlds/apart` are false for one part under two names, and those of `worlds/looks` for a step that reads the next line.

## Primes

"x divides y" is the equation gcd(x, y) = x, on the numbers 1, 2, 3 ... Then divisibility needs no "if": the law that a product goes into a gcd carries `numbers/divisors`.
A prime is `factor(N)`, the smallest prime that divides N. Every prime p is factor(p), so a theorem about factor(N) is one about all primes. That a number has a prime factor is
assumed.

Unique factorization is granted, as "two numbers with the same part at every prime are the same". `where(x, y)` is a prime at which x and y differ, if there is one, so "for all primes" is one
equation, about that prime. `primes/factorization` has what follows.

The numbers of `primes/lucas_lehmer` are others: 0 and those below it too, as in the known theorem. So it can't be imported together with `numbers/divisors`, whose laws fail for 0. It says that 2^p - 1
is a prime factor of itself if it passes the test, and for p > 1 that means the same in both.

Induction over 1, 2, 3 ... needs no rule for each claim: `numbers/induction` has it for any function F, where `last(F, v)` is the one place at which the step has to be known. So Fermat's little theorem follows
from (x + y)^p = x^p + y^p modulo p, which is granted, and the gcd of 2^a - 1 and 2^b - 1 from Bezout's identity, which is granted too.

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
`programs/compose` has three rules on trust: do p and then q, do both, and fix the first input of p. With them and programs for the two halves of
a pair and for `pev`, `programs/recursion` proves Kleene's recursion theorem: for every program `goal` there is a program that does what `goal`
does on the pair of that program and the input. The tests run these rules on programs. One of them makes a program that gives its own text, and
another a factorial that calls itself through its text.

`programs/loops` adds two rules on trust: a choice, and a program that repeats its body until the body says stop.

`programs/run` assumes one thing about running a program: it gives one value at most. `relations/pairs` assumes that all things have a pair, so
its world is infinite; `tests/test_check.py` runs it on 4 programs, 4 inputs and their pairs, for theorems where that is enough.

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

A theory chooses its own foundation. Here a wire is a value in `algebra/`, `arrays/`, `numbers/`, `lenses/` and `worlds/`, a program in `computability/`, a term or an arrow in `categories/`, and a relation in `relations/`, `programs/`, `terms/` and `sets/`. Rules of one are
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
mathematicians believe has the kind `believed`, and then the line says ONLY BELIEVED. There is none so far. byssus itself uses no granted theorem, of either kind, to change a program.

A granted theorem speaks of a box of its own, not of ours: that there is a most general unifier doesn't say that our `unify` finds it. That is the theorem to prove.
The exception is a box that is the textbook's definition, written as a program: filling in, the first difference, the variables of a term. For those `tests/test_granted.py` compares the
definition with the program that byssus runs, on random terms.

| Granted | What it validates |
|---|---|
| `granted/division` (known since Euclid, who uses it without stating it) | `rem_add`, `rem_mul` and `rem_low`, which `numbers/sizes` assumes (`numbers/division`) |
| `granted/enumeration` (after Turing, 1937) | our recursion theorem gives Rogers's, for any program (`programs/fixed_point`) |
| `granted/rogers` (1967), `granted/smn` (Kleene, 1938) | the recursion theorem, without our own way to it (`programs/rogers`) |
| `granted/unification` (Robinson, 1965) | `unify` gives a most general answer (`unification/robinson`) |
| `granted/power_of_sum` | Fermat's little theorem (`numbers/powers`) |
| `granted/bezout` (1779) | gcd(2^a - 1, 2^b - 1) = 2^gcd(a, b) - 1 (`numbers/powers`) |
| `granted/square_of_two` | a prime that divides 2^p - 1 is 1 or 7 modulo 8, for an odd p (`primes/mersenne`) |
| `granted/factorization`, `granted/square_part` | divisibility at every prime, and no square is a prime times a square (`primes/factorization`) |
| `granted/lucas_lehmer` (Lucas, 1876; Lehmer) | 2^p - 1 is prime in our sense if it passes (`primes/lucas_lehmer`) |
| `granted/sum_of_divisors` | what the even perfect numbers are (`primes/perfect`) |
| `granted/mangoldt_sum`, `granted/invariant_weight`, `granted/weight_size` (Alexeev and others, 2026) | Erdos problem 1196 (`primes/primitive_sets`) |

The others are there to make proofs shorter:

| Granted | What it shortens |
|---|---|
| `granted/star`: three laws of star (Kozen, 1994, for two of them) | `relations/repeat` and `relations/loops` |
| `granted/gcd_lcm`: gcd and lcm are a distributive lattice, and products respect it | `numbers/divisors` |
| `granted/elimination` (Martelli and Montanari, 1982): a solution of x = t gives the same after x is replaced by t | `terms/rounds` |
| `granted/truth_tables` (Post, 1921): what holds in every row of its truth table can be proved | the theorems about "if" and nothing else, in `unification/` and `computability/substitutions` |
| `granted/presburger` (1929): the same for whole numbers with sums and order | the order of whole numbers in `unification/` |
| `granted/first_difference` (Robinson, 1965) | `unification/loop` |
| `granted/composition`, `no_occurrence`, `occurs_check`, `solved_form`, `fewer_variables`: textbook lemmas about substitutions | `unification/loop`, `unification/answer` |

`truth_tables` and `presburger` are one theorem each, with many rules: a rule for each statement that a proof needs. A test computes all rows of all truth tables, and tries the others on random numbers.

`granted/README.md` lists all of them, with the ones that we have a proof of. `tools/granted.py` writes it.

A shorter proof is not a proof of more: what rests on these is proved up to them. Our longer proofs, without them, are in `known/` of byssus-proofs, a download beside each release. `numbers/sizes` still assumes its laws, because `numbers/division` needs more small laws about sums, products and choices than the three it gives.
`tests/test_granted.py` tries each granted theorem on numbers, finite relations, programs and terms, as a wrong copy of a true theorem would prove anything.

`mersenne/` shows what a granted theorem saves. To prove that 2^P - 1 is prime,
`mersenne/trial_P` tries every divisor up to the root, with nothing granted. `mersenne/lucas_P` says the same and does P - 2 rounds of arithmetic, because Lucas and Lehmer's test is granted (`granted/lucas_lehmer`):

| P | steps, nothing granted | steps, one theorem granted |
|---|---|---|
| 3 | 29 | 41 |
| 7 | 110 | 73 |
| 13 | 822 | 121 |
| 31 | 418,169, 43 minutes to check | 265, 1.5 seconds |
| 127 | about 10^20, not run | 1,033, 6 seconds |

Neither kind is the shortest: proofs for 31 with 93,796 steps and with 91 are known to us, and this version doesn't write them yet. The two proofs for 31 are not in the library: `tools/mersenne.py` writes them, and those for other exponents. Both kinds of proof have arithmetic on constants on trust, such as 14 mod 7 = 0, one rule for each fact
(632 for P = 127). Python works them out, and `tests/test_mersenne.py` does it again.

The price is that nobody questions a granted theorem. Without its condition 1 < p this one looks as good, is false for p = 1, and Chyp accepts a proof of 0 = 1 in 29 steps:
`python tools/mersenne.py --root /tmp/wrong wrong` writes it. So copy the conditions, and try a granted theorem on real values, as the test does. And a theorem about a general notion
doesn't say that a program of ours is right: that link still has to be proved.

## How to add a theorem

Write `given.chyp` and `says.chyp`, find the proof in any way, and run `check.py`. `tools/from_twee.py` asks the prover Twee for the proof of
one theorem of `says.chyp` and prints it, with `python tools/from_twee.py TWEE sets/pairs every_first`. It is told the rules that you name behind that, or all. The tests and this tool read the laws from the Chyp files, as terms (`tools/theories.py`),
so what the tests try on real numbers, sets and programs is what Chyp was given. `tools/split.py` makes a theory out of one file with everything in it,
`tools/shorten.py` shortens a proof of which most steps only copy and reorder,
and `tools/knit.py` joins neighbouring steps into one `simp`. Where the two sides differ in the order of the copies of some wires, it goes through a diagram with marked copies:
`copy.turned` is `copy ; sw`, and it is also `copy`. One step to such a diagram and one from it put the copies of all wires in another order.

## What is missing

- **Size.** 128 theories and 2,762 theorems, with 13,165 steps and 26 granted theorems. mathlib's page says 301,380 theorems.
- **Axioms of sets.** For sets that are programs: extensionality, regularity, the empty set, pairs, union, infinity, separation, and replacement when a program
  finds y from x. The power set is there with the parts that a program can find. The full one needs somebody outside the programs (`person` in `sets/power`), and
  is there for one level: not the power set of a power set. Full replacement and choice are missing.
- **Fewer rules on trust.** Lean's proofs usually rest on 3 axioms. Here a theory rests on up to 200 rules, as `tools/check.py` counts them, and `mersenne/` on up to 1,021, nearly all of them arithmetic on constants.
- `check.py` starts from zero each time.

## Licence

Copyright 2026 WIDIP LLC, [Apache License 2.0 with LLVM Exceptions](LICENSE).

## Credits

Chyp is by Aleks Kissinger. Most proofs were found by [Twee](https://github.com/nick8325/twee), by Nick Smallbone. Neither is included.
