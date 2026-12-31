# The theorems of byssus

Like mathlib for Lean: proofs that nobody has to read, on top of general notions that everybody uses. It is pure mathematics, apart from the library that
programs import (`byssus/prelude`), and it needs no byssus, except to test two theories about its boxes: only [Chyp](https://github.com/akissinger/chyp), by Aleks Kissinger, a prover for string diagrams, which judges every step.

    pip install lark
    git clone https://github.com/akissinger/chyp /tmp/chyp && git -C /tmp/chyp checkout 3d2848361e261b07a86daaacf70b2b4b018affcf
    PYTHONPATH=/tmp/chyp python tools/check.py               # all of it, half an hour or less on 4 cores, nearly all for unification/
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
| `logic/boolean` | "and", "or", "not", from Huntington's axioms | 380 |
| `relations/basics` | relations, from Tarski's axioms | 268 |
| `relations/inside` | "all that is related to x is related to y", for any relation | 233 |
| `relations/single` | relations that give one value at most, made from any relation | 145 |
| `relations/solutions` | where two relations give the same, for any two: solving an equation | 180 |
| `relations/most_general` | solving part of an equation first, and then what is left, gives the most general solution | 2 |
| `relations/repeat` | doing R again and again, with induction as an equation (Pratt, 1990) | 127 |
| `relations/loops` | rounds and a way out: what every round keeps, the loop keeps | 131 |
| `relations/until` | a loop with rounds that give one value gives one value | 67 |
| `relations/pairs` | pairs from two projections | 122 |
| `relations/fixed` | constants, and maps made from maps | 165 |
| `relations/graphs` | when two maps give the same | 176 |
| `relations/seen` | from what holds of a pair to a relation between its halves | 66 |
| `relations/trees` | programs that do the same on both halves of a pair: one step | 284 |
| `relations/tree_induction` | induction for them: what one step keeps, the program keeps | 58 |
| `relations/diagonal` | no column of a relation is the set of all x that are not related to themselves | 13 |
| `programs/run` | the relation that a program computes, where programs are data | 52 |
| `programs/compose` | programs made from programs, in three rules | 48 |
| `programs/recursion` | the recursion theorem: a program can use its own text | 100 |
| `programs/loops` | a choice between two programs, and a program that repeats: it does its rounds and nothing else | 86 |
| `programs/yields` | programs as sets: a program lets out what it gives on any input. Programs for the empty set, a pair and a union | 492 |
| `programs/invariants` | what every round of a program keeps, the program keeps | 58 |
| `programs/halting` | no program ends on exactly the programs that don't end on themselves | 2 |
| `terms/filling` | filling in a variable changes nothing for a substitution that is a solution already | 308 |
| `terms/clue` | what solves an equation solves the first difference between its two sides | 210 |
| `terms/rounds` | a round of unification keeps the solutions | 291 |
| `terms/unification` | so does any number of rounds | 32 |
| `sets/russell` | the same for "is a member of" | 2 |
| `sets/extensionality` | axiom: sets with the same members are the same. There is at most one empty set, and one {x} | 61 |
| `sets/processes` | sets as processes that let things out, with Turchin's equality (1987). For them the axiom of extensionality is a theorem | 538 |
| `sets/programs` | the axioms of the empty set, pairs and union hold for these programs, with Turchin's equality, and they are regular | 205 |
| `sets/replacement` | for the same programs, replacement when a program finds y from x (Turchin's limited form), and separation | 460 |
| `sets/infinity` | a program lets out 0, 1, 2 ..., nothing else, and it is a regular set. So the axiom of infinity | 684 |
| `sets/power` | the set of the parts that a program can find, and no program gives the full power set: that needs an answer from outside | 686 |
| `sets/pairs` | axiom: all x and y have an ordered pair. First and second give one value | 17 |
| `algebra/group`, `algebra/halving` | values that can be added, and that have a half | 62 |
| `bilinear/tensor`, `bilinear/products`, `bilinear/lists` | what a list of products computes depends only on its sum in the tensor product, for any product that is linear on both sides | 409 |
| `algebra/multiples`, `algebra/vectors` | multiples by whole numbers, and sums of up to 48 values: one theorem for each number, because Chyp can't say "for every n" | 5,115 |
| `algebra/sums` | sums of any length. The length is a wire and induction is one equation, so one theorem holds for every length | 134 |
| `algebra/additive` | a map that keeps the sum of two values keeps sums of any length. Taking a factor out and turning a double sum around are the same theorem | 56 |
| `matrices/products`, `matrices/three` | (A B) C = A (B C), for matrices of any size over any ring | 322 |
| `matrices/strassen` | Strassen, 1969: two 2×2 matrices with 7 products, also when the entries are matrices | 28 |
| `lenses/laws` | reading a part of a whole, and replacing it: what follows from three laws | 32 |
| `lenses/fitted` | lenses that give back what was put, cut to size, and running a program on the part | 32 |
| `lenses/inside` | a lens inside a lens is a lens | 49 |
| `lenses/apart` | two lenses that are apart: neither changes what the other reads, and together they are one lens | 89 |
| `lenses/pairs` | the two halves of a pair are lenses, and they are apart | 29 |
| `numbers/sizes` | numbers cut to N bits, for any N, with a sign and without. Two's complement is a definition here, and its laws are theorems about remainders | 126 |
| `numbers/cuts` | 175 rules of byssus about numbers cut to 8, 16, 32 and 64 bits, from `numbers/sizes` and ten laws about single bits | 1,467 |
| `lenses/processor` | memory, registers and arrays of byssus are lenses: 50 of its rules follow | 476 |
| `worlds/steps` | a wire that carries a state through a program: one step after another, with something beside it, and programs that don't touch the state | 18 |
| `worlds/looks` | steps that only look: they can change order, be done once instead of twice, or be left out | 12 |
| `worlds/through` | a step on a part of the state is a step on the whole | 30 |
| `worlds/inside` | going into a part of a part is going in once | 7 |
| `worlds/apart` | steps on two parts that are apart can change order, and neither sees the other, whatever programs they are | 47 |
| `worlds/imitates` | a world that gives the same answers as another can take its place | 27 |
| `worlds/printing` | what was printed only grows at its end, and what was there before changes nothing | 6 |
| `worlds/files` | saving and loading, if files are lenses that give back what was put | 29 |
| `worlds/talk` | a program and the world in turns: a small world that a larger one imitates can stand for it | 12 |

The theorems about sets are short because the work is in theories that are not about sets. In `relations/inside` the notion is an adjunction
(`inside_use` and `inside_make`): before it, the prover did not find in 40 seconds that "is a subset of" is transitive; with it, 10 steps.

`computability/substitutions` was the opposite: 4,215 steps, because each induction started from the bottom. With one theorem about trees, `by_halves`, for any claim, it has 155.

## Unification

`unification/` proves what a program does, `unify`, the one that byssus comes with. For all terms a, b and all substitutions theta, with m = unify(a, b):

- theta solves m exactly when theta(a) = theta(b), and if there is no answer, no theta makes a and b equal (`unify_solutions`, `unify_no_all`)
- m(a) = m(b), and filling in m twice is filling it in once (`unify_solves_all`, `unify_twice_all`)
- if theta(a) = theta(b), then theta(m(u)) = theta(u) for all u: m is the most general (`unify_general_all`)
- so m is the coequalizer of a and b, said term by term (`unify_coequalizer_all`)

| | What it is about | Steps |
|---|---|---|
| `unification/basics` | choices and equality: what follows from "a choice can be made before a program runs or after" and "if x = y, one can stand for the other" | 159 |
| `unification/order` | the order of whole numbers, from three laws and those of adding and taking away | 442 |
| `unification/texts` | a program that is written as text, and running it: the 14 ways to build one | 67 |
| `unification/running` | the programs that call themselves are made with one text, `text.rec`. They are what the case study says, and running the text of each part does what the part does | 275 |
| `unification/quotes` | the same for the programs that only the proofs run | 19 |
| `unification/trees` | one induction for any claim about all terms, `by_halves`, with the claim as the text of a program | 52 |
| `unification/turns` | the copies of a wire may come in any order: the moves that several theories use | 1,334 |
| `unification/ends` | the programs below end, if the 10 that call themselves do | 13 |
| `unification/choices` | choices inside choices: a condition that is known may be asked again, and conditions may change places | 21 |
| `unification/guards` | a condition that was asked further out can be left out further in | 10 |
| `unification/filling` | filling in what solves an equation changes nothing, and a variable never equals a term that has it inside | 543 |
| `unification/substitutions` | one more binding in front of a substitution, and what it does to a term | 688 |
| `unification/variables` | which variables a term has, and how many. Filling one in uses it up, so the rounds end | 416 |
| `unification/first` | the first difference between two terms: what it says about the solutions, and when nothing can make it equal | 507 |
| `unification/loop` | the rounds of the program: theta solves what comes out of any number of rounds exactly when it solves what went in, and one round more than there are variables is enough | 1,484 |
| `unification/answer` | the theorems above, about `unify` itself | 316 |

Read `unification/program.chyp` and `unification/answer/says.chyp`. A first proof had 204 MB, and this one has 4.0. Four things made it short: two inductions over the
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

`terms/` proves it for unification: before and after any number of rounds, the solutions are the same. Two ideas make it short. A substitution is
known by what it gives for variables, as a set is by its members, so filling in a variable needs no induction over terms. And the first
difference is found by going down only, so what solves an equation solves it too.

The four theories in `terms/` have 1,496 steps. They say less than `unification/`: not when to stop, not that two different constants or a variable inside its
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

A theory chooses its own foundation. Here a wire is a value in `algebra/`, `numbers/`, `lenses/` and `worlds/`, a program in `computability/`, a term or an arrow in `categories/`, and a relation in `relations/`, `programs/`, `terms/` and `sets/`. Rules of one are
not true in the others, so theories that mix them need a proof that they may.

## How to add a theorem

Write `given.chyp` and `says.chyp`, find the proof in any way, and run `check.py`. `tools/from_twee.py` asks the prover Twee and writes its
answer as a theory, with `python tools/from_twee.py TWEE sets/pairs`; the questions are in `tools/theories.py`. Asked again, Twee may find another proof. `tools/split.py` makes a theory out of one file with everything in it,
`tools/shorten.py` shortens a proof of which most steps only copy and reorder,
and `tools/knit.py` joins neighbouring steps into one `simp`. Where the two sides differ in the order of the copies of some wires, it goes through a diagram with marked copies:
`copy.turned` is `copy ; sw`, and it is also `copy`. One step to such a diagram and one from it put the copies of all wires in another order.

## What is missing

- **Size.** 101 theories and 4,083 theorems. 1,365 of these are the tables of `algebra/multiples`, `algebra/vectors` and `bilinear/lists`, and 279 are small steps about the texts of programs and the order of copies in `unification/running`, `unification/texts` and `unification/turns`. mathlib's page says 301,380 theorems.
- **Axioms of sets.** For sets that are programs: extensionality, regularity, the empty set, pairs, union, infinity, separation, and replacement when a program
  finds y from x. The power set is there with the parts that a program can find. The full one needs somebody outside the programs (`person` in `sets/power`), and
  is there for one level: not the power set of a power set. Full replacement and choice are missing.
- **Fewer rules on trust.** Lean's proofs usually rest on 3 axioms. Here a theory rests on 5 to 123 rules, the ones about `unify` on up to 118, and in some theories several of them follow from others.
- `check.py` starts from zero each time.

## Licence

Copyright 2026 WIDIP LLC, [Apache License 2.0 with LLVM Exceptions](LICENSE).

## Credits

Chyp is by Aleks Kissinger. Most proofs were found by [Twee](https://github.com/nick8325/twee), by Nick Smallbone. Neither is included.
