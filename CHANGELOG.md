# Changes

## 1.0.0

The first public version. Write a program as a string diagram, in the language of [Chyp](https://github.com/akissinger/chyp), by Aleks Kissinger, and get a small Linux program,
with proofs for the steps that changed it.

**Run and build**

- `byssus run FOLDER ARGUMENTS` runs a folder of Chyp files as a program. The folder needs nothing but its own code:
  `byssus run examples/search -n TODO .` runs a file searcher, in the clone of byssus. The first run compiles the searcher.
- `--release`, for `run` and `compile`, runs the strongest supercompiler first. That specializes calls whose first inputs are written in the program: a small
  interpreter with the factorial in it goes from 1,606 instructions to 292. Programs whose loops work on memory, such as the file searcher, gain nothing.
- `examples/from-python` translates a small part of Python into Chyp: functions, whole numbers, pairs, `if`, `while`, `for`, `break` and `print`. It refuses the rest, with
  the line and the reason. That a translation does what Python does is tested, not proved.
- `byssus compile` makes a native program for Linux on x86-64, without libc: whole numbers, lists, strings, files, the network, installed C libraries.
- `lib/io.chyp` has a box for each end of C's `main` and for printing and reading a line, so a first program moves none of those wires by hand. `byssus new`'s
  AGENTS.md lists them next to their C.
- `compile` reads the assembly that it wrote back, and compares every way through each function with the diagram of its instructions. If they differ, there is no
  program. It names the functions that it could not follow.
- `compile` also compares those diagrams with the Chyp source, piece by piece, on unknown inputs. If they differ, there is no program. It names the pieces that it could not
  compare: those that work on arrays, `jit`, a few that are too long, and some that shift or cut numbers. This checks each program that is compiled. It is not a proof about the compiler.
- `compile` shares work over the cores by itself, when `main` calls a program that calls itself several times side by side. The answer can be a number, a pair, a list or a tree. Three such
  programs with a number as answer took about a third to 40% of the time with one thread, on 4 cores; sorting a list took 57%. `--threads 1` turns sharing off. That the
  answers of the parts give the answer of the whole is proved in Chyp, in `byssus-proofs`. That the compiled program does the same is tested, not proved.
- Where a number can never fit in 64 bits, whatever the input, `compile` goes straight to the error and leaves out the code after it. Why such a number never fits is proved for words of
  any size. That the compiler follows those theorems is tested, not proved.
- `byssus-linux-x86_64`, attached to this release: a live shell for Chyp, `byssus run`, and `byssus specialize` with `--no-proof`, in one native program, written in Chyp, that
  needs nothing installed. The other commands, and proofs, need Python and the byssus package. Numbers in it have 64 bits. Tested, not proved, and tried on Linux 6.18 only.

**Prove**

- `byssus specialize` fixes the first inputs of a program. There is one supercompiler, after Turchin, with a setting: `--whole` follows a call together with what waits
  for its answer. It is itself a Chyp program and can be applied to itself.
- x86-64 assembly is a source language, like Chyp: from gcc, from clang or written by hand. `byssus optimize` rewrites it and can fix its inputs, `byssus equal`
  proves two functions equal, `byssus execute` runs a whole program step by step, and `byssus asm` draws it. Not all of x86-64: of the 130 functions of zlib 1.3.1,
  compiled by `gcc -O2`, byssus reads 37. Most of the others call a function of another file.
- `optimize` writes the test of a loop at its end, `x % d == 0` as one product and one comparison, and a branch that only picks a value without a jump. Of nine loops from
  Rosetta Code, compiled by `gcc -O0`, it made six about as fast as `gcc -O3` does. The other three take 21 to 48% longer. The proof covers these steps too.
- Its laws about dividing, remainders, carries, digits, and what a test has shown are proved, for words of any size, from small laws about whole numbers in `category/numbers` and `machine`. Those stay
  on trust: they are tested, and z3 proves many of them. The first `optimize` on a computer reads these proofs and takes some seconds longer.
- `optimize` takes functions that read memory and test a length that isn't known, such as rapidhash for keys of up to 16 bytes. Loops that read memory are still refused.
- `optimize` and `compile` choose registers with the same code. A function may use more than the nine registers that C gives away freely: `optimize` then saves and gives back six more, and
  keeps up to 16 numbers on the stack below `rsp`. That is safe in Linux programs, and not in a kernel.
- `byssus check` says what each proof rests on, and refuses what it can't see to be true. `byssus draw` shows a proof as pictures.
- `byssus draw --in LANGUAGE` draws a program in one of five graphical languages for monoidal categories, after Peter Selinger's survey, one for each kind of category in
  "Programs as Diagrams" and one for loops. For a law it draws both sides and says if they are the same drawing there. That is tested, not proved.
- `byssus moves` shows a proof as a diagram with the rules that fit it, and writes the one that you choose as the next step: in text for an agent, or with
  `--page` in the browser with the mouse. Every step goes through `byssus check` like any other.
- `byssus laws FOLDER` says in one line whether a program keeps the laws that people wrote for it. With `--seal` it refuses laws that were changed, so a coding agent
  can work on the program and the proofs and can't change what they have to show. The laws are about the Chyp program; that the compiled one does the same is tested.
- `theorems/`: a library of pure mathematics in Chyp, 204 theories and 4,958 theorems, in 20,284 steps. New: sums of any length, (A B) C = A (B C) for matrices of any size over any ring, prime
  numbers up to quadratic reciprocity, polynomial time and NP, arrays with any number of axes, groups, rings, lattices and categories from one definition each, sets from Lawvere's axioms about maps, with Cantor's theorem and the numbers, the real numbers, and the laws of a computer, kept by two languages: byssus's programs and lists of clauses as in Prolog.
  `tools/shorten.py` there shortens proofs that mostly copy and reorder.
- **74 known theorems and one conjecture are granted there: assumed, not proved by us.** Each has a file in `theorems/granted` with its source, what we have read of it, and a proof in another prover if there is one. The
  74 are proved elsewhere. **The conjecture is Goldbach's, above 4 * 10^18, where no computation has reached. It is only believed: nobody has proved it.** Only `primes/goldbach_follows` and `primes/three_primes` rest on it, and the check says so. Together they are 444 rules. `tools/check.py` in `theorems/` says which theorems rest on which of them, and our tests try them on real values.
  The laws that we assume in our own words, in each `given.chyp`, can be wrong too, and Chyp can't see that. We searched for a proof that any two values are equal, in each theory for 8 to 60 seconds, and the search can't read every law. None was found in the theories as they are now, but that search had also missed one that was there, in `unification/machine` (see "Know before you use it" below). So it is no proof that there is none.
  Three of the granted bounds for Chen's theorem, `chen_lower`, `chen_middle` and `chen_switch`, use 7.8, 12.8 and 2.6. These numbers are our rounded reading of the paper, not its text. Only Chen's theorem rests on them.
  For 13 we have a proof of our own, at least in part. byssus uses none of them: they are only in `theorems/`, which the package doesn't import.
- What a granted theorem saves: that 2^31 - 1 is prime takes 93,796 steps by trying divisors, and 91 with the test of Lucas and Lehmer granted. Erdos problem 1196 is stated and derived from three granted facts
  of the paper that solved it.
- `theorems/worlds`: programs that carry a state, such as memory, files or what was printed. A step on a part is a step on the whole, and steps on
  separate parts can change order. That Linux keeps the laws about files is assumed: they are tested on real files, not proved.
- `theorems/unification` proves that `unify` gives the most general answer, in 2,100 steps, up to eight of the granted theorems, such as Robinson's about the first difference of two terms. That
  12 of the programs in it end is taken on trust, one rule for each one that calls itself, and so is that calling one of the named programs there is running it. A proof without granted theorems, where the text of a program is a box, is in `byssus-proofs`.
  Chyp accepts every theory in `theorems/`, in about 10 minutes on 4 cores.
- `byssus-proofs`, attached to this release, has the proof about sharing work, and those of eleven library theorems that byssus uses as rules: about unification, 5,210 steps, and about
  products of matrices, 1,424 steps. Chyp accepts them, and the README there says how to check. The proofs about matrices and about sharing assume a law about choices that is false
  for a program that can run any program it is given. None there can, and `named.py` checks that. We know of no proof of x = y from what they assume, and haven't shown that there is none. `byssus-proofs` also has AlphaEvolve's 4×4 matrix
  product with 48 multiplications, and the rational version by Dumas, Pernet and Sedoglavic, derived from the general theorem in `theorems/bilinear`, also for matrices
  cut into blocks again and again.
- Parts of byssus are written in Chyp too, beside the Python: the supercompiler, whether a program ends, from a diagram to a program, and in the compiler which register
  holds what. The tests compare the two.
- byssus reads its own Chyp files once and keeps the result in `~/.cache/byssus/ready`, so commands start faster. `byssus check` reads every file each time.
- `lib/machine/common.chyp` has short names for diagrams that many programs repeat, such as `branch`: choose one of two programs and run it.
- **With Chyp alone, x = y follows from the laws of byssus's own library**, through `run_ite`: see `examples/unsound/x_is_y.chyp`. `byssus check` refuses that file, because it erases a run that may never end. So
  a proof from these laws needs both: that Chyp, or byssus's copy of its checker, accepts every step, and that `byssus check` finds no such erasing. `byssus check` accepts 14 of the 15 proofs in `examples/`. It refuses
  `from-python/isomorphism_proof.chyp`, which erases programs that it can't see end: that they do is assumed there.
- Chyp judges every step of the proofs in `examples/` and accepts them, in a few minutes: `tools/upstream_check.py`. The script reads the imports for Chyp, each file once; with
  `--every-import` Chyp reads them itself, which takes about 40 minutes.

**What is proved, and what is trusted**

The library has 11,677 laws, and proofs start from them. `byssus check` takes every row below the first on trust, 1,148 laws. 129 of these, in `x86/flags`, `x86/arithmetic`, `x86/memory` and `x86/shift`, do have a proof in
Chyp, in the folders `derived` there: they stay on trust in their own files so that `optimize` doesn't read the proofs each time. More than half of the proved laws are steps on the way to those 129.

| Laws | | |
|---|---|---|
| Proved in Chyp | 10,529 | 90% |
| Follow from other laws, and the proofs are not written in Chyp yet | 11 | 0% |
| Proved by z3 for all 64-bit numbers, with our model of the boxes in Python | 449 | 4% |
| True if every program is a function: its result can be copied and erased | 467 | 4% |
| Only tested | 221 | 2% |

The code of byssus is about 24,000 lines of Python, without empty lines and comments:

| Code | | What checks what it makes |
|---|---|---|
| Finding proofs, optimizing, picking instructions, specializing | 30% | a proof, or, for the assembly of `optimize`, reading it back |
| byssus's checker, a copy of Chyp's, and what reads the files | 20% | Chyp accepts the same steps. That no step erases a program that may not end, only byssus looks at |
| Compiler | 30% | tests, and for each program comparing its diagrams with the source, and its assembly with the diagrams |
| Commands and the rest | 12% | nothing is claimed about it |
| Turning assembly into diagrams | 6% | tests on the processor |
| Python runtime | 2% | tests |

On trust besides: Python, lark, `as`, `ld`, the processor, Linux, and what each instruction means, which is written in Chyp and tested on the processor.
The library in `theorems/` uses none of this code: Chyp and its own `tools/check.py` judge it.

**Make the files again**

Every file of this release has its SHA-256 below and in `SHA256SUMS`. `tools/release.py`, in a clone of the tag, makes the source archive,
the package and the searcher again and compares. The long proofs are not built by a command: a search found them, so check them with Chyp. The native `byssus` was
built from `examples/shell` on one machine. Nobody has built it on another one yet, so its hash only says that you have the file that we made.

**Know before you use it**

- What is proved, what is only tested and what is assumed is in the [README](README.md#what-is-proved-and-what-is-not). The compiler around the rules is
  tested, not proved.
- Native programs are for Linux on x86-64 only. Whole numbers of 64 bits, no floating point.
- A native program stops with `a number does not fit in 64 bits` when a sum gets too large on the way, even if the end result would fit, and also where `wrap` would cut the number right after. An argument that
  is too large gets the same message.
- `compile` can refuse a correct program with `does not do what its diagrams say`, if its reader is wrong about the assembly. Please report it.
- `optimize` and `byssus asm` can't read a file with a table of very many numbers, such as 1,000.
- `specialize` of a definition with one input takes a known input as the first half of a pair. Its last line says so.
- `optimize` takes one function at a time, and can take from seconds to many minutes. It refuses `/` and `%` of two variables of 32 bits, and `%` of two unsigned variables of 64 bits.
- Specializing the supercompiler itself to an interpreter works in seconds with `mix`, as the manual does. With `smix` it had not ended after 4 minutes.
- `byssus check` only tests the rules that you write yourself, so it can miss a false one, and a false rule proves anything. It names the rules that a proof rests on, and `--strict` exits with 1 for them.
- A native program that uses lists reserves about 1.3 GB of addresses, not memory, and crashes where `ulimit -v` allows less.
- The candidates on PyPI, 1.0.0rc2 and later, are older. Don't use rc2: its `check` accepts a false proof made with a program that never ends. In rc5, four
  theories of `theorems/` rest on a false law and prove nothing. That is corrected since rc6. Another law, in `algebra/sums`, was wrong up to rc9: from it follows x = y, and Chyp accepts that proof
  in rc7, rc8 and rc9 (rc6 has the same law, in an older form). So `algebra/sums`, `algebra/additive`, `matrices/products` and `matrices/three` prove nothing there. That is corrected since rc10. A third one, `branches` in `unification/machine`, was wrong up to rc10, and x = y follows from it too: `theorems/unification`, `terms/unification` and
  `computability/substitutions` prove nothing there, and neither do the proofs about unification and about products of matrices in `byssus-proofs` of that time. That is corrected since rc11. The package
  never had any of `theorems/`. The laws of `theorems/` are assumed: we look for contradictions in them, and don't find every one.
- 1.0.0 is a number, not a promise of maturity: this is a research tool, and commands may still change.

byssus is a project of [WIDIP LLC](https://widip.llc), under the Apache License 2.0 with LLVM Exceptions, so programs that you make with byssus don't have to carry its licence. byssus's checker is a copy of
Chyp's, under the Apache License 2.0. The full list of what is not WIDIP's: [THIRD-PARTY.md](THIRD-PARTY.md).
