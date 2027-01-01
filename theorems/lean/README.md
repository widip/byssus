# The laws about numbers, in Lean

Chyp proves our theorems from laws that we assume and theorems that we grant. This folder asks a second judge, Lean with its library mathlib, whether those laws are true for the real numbers 1, 2, 3, ... It covers `numbers/`, `primes/` and `mersenne/`, with real numbers, logarithms and limits, apart from `primes/primitive_sets` (tables of weights), `numbers/estimates` and `numbers/heights` (for `zeros/`), and `numbers/greater` and `numbers/compared`, which assume nothing of their own. The laws nearest the end of `zeros/` have their own folder, [`zeros/`](zeros/README.md).

- `boxes.txt`: what each box means, for example `gcd`, `factor` (the smallest prime that divides x, and 2 for 1) or `last`. Read this one to know what is proved.
- `base.txt`: facts on those boxes, and the five results that mathlib doesn't have.
- `mertens.txt`: a proof of `granted/mertens`, which mathlib doesn't have: for each n > 1 the sum of 1/p over the primes up to n is between log log n and log log n + 1. By partial summation from n = 72 on, from Legendre's formula for n! and Chebyshev's bound (the sum of log p up to n is at most n log 4); below that, one gap between primes at a time.
- `proofs.txt`: proofs by hand. All other laws get one of a few general tactics.
- `checked.txt`: what Lean has checked, for each theory. A test compares it with what the laws say now.

`tools/in_lean.py` writes what each law says, from the Chyp files, so nobody copies a law by hand.

**What it shows.** In these theories no false thing follows from the laws, such as x = y, unless Lean itself has a contradiction. It also shows that the theorems that are granted there are the theorems of mathlib, in our words. Five results are taken as they are here, as mathlib doesn't have them. `checked.txt` says which theory needs which; most need none. Only one of the five is open:

| Result | What it is |
|---|---|
| Goldbach's conjecture, used above 4 * 10^18 | **open**: believed, and nobody has proved it |
| Goldbach's conjecture up to 4 * 10^18 | a published computation (Oliveira e Silva, Herzog and Pardi, 2014) |
| no large gap between the primes up to 10^27 | a published computation (Helfgott and Platt, 2013) |
| odd numbers from 10^27 on are sums of three primes | proved by Helfgott, given Platt's computation. His text is public, and we don't know of a printed version |
| Chen's three sieve bounds | from published theorems (Bordignon, Johnston and Starichkova, arXiv 2207.09452). The round numbers 7.8, 12.8 and 2.6 in ours are our reading of them |
The names of functions in the granted check of zeros (Platt) have a dummy meaning here, so nothing is said about that one.

**How real numbers, functions and numbers can be one kind of thing.** Chyp's wires have no types, so each box must make sense on everything. There are as many real numbers that can be written with 0, 1, +, *, 1/x, exp and log as numbers 1, 2, 3 ..., so each of these numbers also stands for such a real number, and for a function, and for a sequence. These real numbers are a field with an order, closed under exp and log, and that is all that the laws ask. `goes_is` in `base.txt` shows that our `limit.fails(f, l) = 0` is the limit of the books.

**What it doesn't show.** It says nothing about our proofs (Chyp checks those), nor about theories with other boxes.

## To run it

    curl -LO https://github.com/leanprover/lean4/releases/download/v4.37.0/lean-4.37.0-linux.zip && unzip -q lean-4.37.0-linux.zip
    export PATH=$PWD/lean-4.37.0-linux/bin:$PATH
    git clone --depth 1 -b v4.37.0 https://github.com/leanprover-community/mathlib4 && cd mathlib4 && lake exe cache get     # built files, some GB
    export LEAN_PATH=$(lake env printenv LEAN_PATH)
    cd .../theorems && python3 tools/in_lean.py check /tmp/in_lean

When a law is new: if Lean refuses it, either it needs a proof in `proofs.txt`, or it is false for some number. A box with a new name needs its meaning in `boxes.txt`; without one, Lean is told that it can be anything.
