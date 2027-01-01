# The end of `zeros/`, in Lean

`zeros/riemann` derives the Riemann hypothesis from theorems that are granted. This folder proves in Lean the granted laws nearest the result, in the words of the Chyp files:

| Law | Where it is assumed |
|---|---|
| `zero_mirror`, the functional equation | `granted/functional_equation` |
| `zeta_strip`, the zeros of the zeta function outside the strip | `granted/zeta_zeros` |
| `bound_from_remainder`, from the main inequality to a bound for primes | `granted/bound_from_remainder` |
| `no_zero_right`, from that bound to zeros | `granted/one_sided_criterion` |
| `re_mirror`, `half_twice`, `one_re`, three small facts | `zeros/plane`, `zeros/riemann` |

It also proves `main_inequality`, `riemann` and `generalized_riemann` as `zeros/comparison` and `zeros/riemann` state them, and that the last two say the same as `RiemannHypothesis` in mathlib and `DirichletLZerosOnLine` in the [Lean proof of 2026](https://github.com/leanprover-community/riemann-hypothesis).

- `boxes.txt`: what each box means. Read this one to know what is proved.
- `proofs.txt`: the proofs, by hand. Two of them are adapted from that project (Levent Alpöge, Apache-2.0).
- `rests_on.txt`: lets Lean look through everything that the proofs of the seven laws use. They use neither the main inequality nor the Riemann hypothesis, so nothing goes in a circle.
- `checked.txt`: what Lean has checked. A test compares it with what the laws say now.

`tools/zeros_in_lean.py` writes what each law says, from the Chyp files, so nobody copies a law by hand. Chyp's wires have one kind, so all wires are real numbers here, and points, truth values, characters and cases are written down as real numbers. `data.for` and `case.for` are choices, as their files say: a counterexample if there is one.

**What it doesn't show.** The other 52 granted theorems of `zeros/` aren't checked here, among them all lemmas under Theorems A, B and C. Their headers say where they were checked: in Lean files that aren't in this repository, with the wording compared by eye. The Lean proof of 2026 is used as its project publishes it, built, and wasn't compiled again from its source.

## To run it

It needs 12 GB of disk, 10 GB of memory, and Lean 4.38.0-rc2.

    git clone https://github.com/leanprover-community/riemann-hypothesis && cd riemann-hypothesis && git checkout cd18123 && lake exe cache get
    export LEAN_PATH=$(lake env printenv LEAN_PATH)
    sudo sysctl -w vm.max_map_count=1048576                       # Lean maps some 20,000 files
    cd .../theorems && python3 tools/zeros_in_lean.py check /tmp/Zeros.lean
