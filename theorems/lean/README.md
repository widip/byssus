# The laws about numbers, in Lean

Chyp proves our theorems from laws that we assume and theorems that we grant. This folder asks a second judge, Lean with its library mathlib, whether those laws are true for the real numbers 1, 2, 3, ... It covers `numbers/`, `primes/` and `mersenne/`, with real numbers, logarithms and limits, apart from `primes/primitive_sets` (tables of weights) and `numbers/complex` (complex numbers).

- `boxes.txt`: what each box means, for example `gcd`, `factor` (the smallest prime that divides x, and 2 for 1) or `last`. Read this one to know what is proved.
- `base.txt`: facts on those boxes, and the nine results that mathlib doesn't have.
- `mertens.txt`: a proof of `granted/mertens`, which mathlib doesn't have: for each n > 1 the sum of 1/p over the primes up to n is between log log n and log log n + 1. By partial summation from n = 72 on, from Legendre's formula for n! and Chebyshev's bound (the sum of log p up to n is at most n log 4); below that, one gap between primes at a time.
- `proofs.txt`: proofs by hand. All other laws get one of a few general tactics.
- `checked.txt`: what Lean has checked, for each theory. A test compares it with what the laws say now.

`tools/in_lean.py` writes what each law says, from the Chyp files, so nobody copies a law by hand.

**What it shows.** In these theories no false thing follows from the laws, such as x = y, unless Lean itself has a contradiction. It also shows that the theorems that are granted there are the theorems of mathlib, in our words. Nine results are taken as they are here, as mathlib doesn't have them. `checked.txt` says which theory needs which; most need none. Only one of the nine is open:

| Result | What it is |
|---|---|
| Goldbach's conjecture, used above 4 * 10^18 | **open**: believed, and nobody has proved it |
| Goldbach's conjecture up to 4 * 10^18 | a published computation (Oliveira e Silva, Herzog and Pardi, 2014) |
| no large gap between the primes up to 10^27 | a published computation (Helfgott and Platt, 2013) |
| odd numbers from 10^27 on are sums of three primes | proved by Helfgott, given Platt's computation. His text is public, and we don't know of a printed version |
| Chen's three sieve bounds | from published theorems (Bordignon, Johnston and Starichkova, arXiv 2207.09452). The round numbers 7.8, 12.8 and 2.6 in ours are our reading of them |
| at most 2 n / (phi(q) log(n / q)) primes in a class | the theorem of Brun and Titchmarsh, with the constant of Montgomery and Vaughan (1973) |
| bounds for the primes in a class, for moduli up to 1200 | proved with computations (Bennett, Martin, O'Bryant and Rechnitzer, arXiv 1802.00085) |
| the primes in classes are spread evenly on average, counted by von Mangoldt's function | the theorem of Bombieri and Vinogradov (1965). No theory uses it yet |
| the same for the number of primes | the same theorem in the form that sieves use (Maynard, arXiv 2006.07088). No theory uses it yet |

The names of functions in the granted check of zeros (Platt) have a dummy meaning here, so nothing is said about that one. The laws that have the generalized Riemann hypothesis as a condition (`granted/grh_ternary`, `grh_near`, `grh_classes`) are true here because we let the hypothesis be false in this world: `off.line` is a zero off the line. So they contradict nothing, and Lean says nothing on whether they hold for the real zeros.

**How real numbers, functions and numbers can be one kind of thing.** Chyp's wires have no types, so each box must make sense on everything. Take the sequences that can be written with 0, 1, +, *, 1/x, exp, log, pi, sums, products, the functions of the laws, and limits (`Written` in `boxes.txt`). There are as many real numbers among them as numbers 1, 2, 3 ..., so each of these numbers also stands for such a real number, and for a function, and for a sequence. These real numbers are a field with an order, closed under exp and log. `all_written` in `base.txt` shows that each function here is such a sequence, so a sequence that rises and has a bound has its limit among them too, and that is all that the laws ask. `goes_is` in `base.txt` shows that our `limit.fails(f, l) = 0` is the limit of the books.

**What it doesn't show.** It says nothing about our proofs (Chyp checks those), nor about theories with other boxes.

## Functions, sums, matrices, lenses, arrays, modules, finite sets and steps: `sums/`

The laws of these 43 theories need another world, where a function is a value and functions are added place by place: `core/operations`, `maps`, `rings`, `functions`, `recursion`, `pairs`, `modules`, `finite_sets`, `double_sums` and `module_sums`, `algebra/folds`, `group`, `sums`, `additive`, `halving`, `pairings` and `scalars`, `matrices/products` and `three`, `bilinear/tensor` and `products`, `lenses/laws`, `fitted`, `apart`, `pairs` and `inside`, `polynomials/shapes` and `operations`, `arrays/cells`, `ranks`, `numbered`, `jagged`, `loops` and `tensors`, `worlds/steps`, `looks`, `through`, `printing`, `imitates`, `inside`, `talk` and `files`, and "if x = y, then".
`sums/world.txt` is one: a value is a function from the numbers 0, 1, 2, ... to the fractions, and by pairs of numbers it is also a sequence of such values. There are as many values as there are moves and doings that the laws can name, so each value is also read as one move and as one doing. A finite set is a list of values, and its functions are read as they are written down, step by step. The functions of `polynomials/shapes` are those that its words can write, and two ways to write one function are one value; so a lens, which is a pair of functions, is the same value also when it is made of two lenses. Each value is also one shape, a tree, so induction over shapes is induction over trees. In this one world all 205 laws hold, and
none and next(none) are two things. So x = y doesn't follow from them, unless Lean has a contradiction. It did follow once, from an older form of the laws. `python3 tools/sums_in_lean.py check /tmp/sums` checks it in 15 s. In `bilinear/products` the product of two values is always 0 in this world, which is enough to show that the laws agree. Not in it: `lenses/processor`, whose laws are about bytes.

## To run it

    curl -LO https://github.com/leanprover/lean4/releases/download/v4.37.0/lean-4.37.0-linux.zip && unzip -q lean-4.37.0-linux.zip
    export PATH=$PWD/lean-4.37.0-linux/bin:$PATH
    git clone --depth 1 -b v4.37.0 https://github.com/leanprover-community/mathlib4 && cd mathlib4 && lake exe cache get     # built files, some GB
    export LEAN_PATH=$(lake env printenv LEAN_PATH)
    cd .../theorems && python3 tools/in_lean.py check /tmp/in_lean

When a law is new: if Lean refuses it, either it needs a proof in `proofs.txt`, or it is false for some number. A box with a new name needs its meaning in `boxes.txt`; without one, Lean is told that it can be anything.

## Programs: `programs/`

The laws of `computer/laws`, `halting` and `rice`, `core/texts`, `core/programs`, and `computability/truths` and `rice` are about programs, and a run may have no answer. `programs/world.txt` takes mathlib's partial recursive functions: a program is the number of a code, run is mathlib's `eval`, pev is its `curry` (the s-m-n theorem), and a pair is its pairing of numbers. A law says that the same things come out on both sides. All 117 laws hold, for any computable g, e and t, any programs a and b and any q of `computer/rice`. They include that a box can be copied or erased, where a theory says so. So these laws are true of all computable functions. Left out are the nine laws in `computer/rice` named `supposed_...` and `by_cases`: they say what Rice's theorem supposes of q, and the theory shows that there is no such q. `python3 tools/programs_in_lean.py check /tmp/programs` checks it in 15 s.

## Programs that take time: `steps/`

mathlib's partial recursive functions have no clock, so the laws of `complexity/steps`, `polynomials`, `quick` and `problems`, with `core/texts`, `core/programs`, `computability/truths`, `granted/sums` and `granted/if_then_else`, hold in a second world. `steps/world.txt` has a small language of its own: eleven kinds of text (one after another, both, always, same, the two halves, run, equal, fill, add, multiply), and for each text one rule that says what a run gives and what effort it takes. A run has one answer and one effort at most. The size of a value is the number of pairs in it and of their ends. A polynomial is a term of 1, n, sums, products and one inside another. All 141 laws hold there. The same program checks both worlds: `python3 tools/programs_in_lean.py check /tmp/programs steps`, 10 s.

Not in it: `complexity/hard` (the theorem of Cook and Levin is granted there, and mathlib doesn't have it), and `computer/time`, where a program may be a set of clauses, with many answers and many times.
