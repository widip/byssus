# Changes

## Not released yet

- byssus needs Python 3.11 or later. 1.3.0 is the last version for Python 3.10.

## 1.3.0

**Theorems**

- `theorems/` has 276 theories and 9,425 theorems, in 34,553 steps. 102 known theorems and one conjecture, Goldbach's above 4 * 10^18, are granted there.
- `theorems/standard/`: fourteen standard facts of algebra, number theory and analysis. The public Lean proof [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) uses them, most of
  them inside longer proofs. Chyp checks every step, and they don't rest on that proof. Most rest on granted theorems, taken from mathlib, Lean's library, or from books, and on laws of our own that say what a ring, a module, a
  representation or a prime spectrum is here.
- New for them: commutative rings with a one (`core/commutative_rings`), subgroups, cosets and quotients (`core/subgroups`), complex numbers with exp (`numbers/complex`), and conditions inside conditions (`logic/conditions`).
  `tests/test_standard.py` tries every law on real matrices, groups, polynomials and modules, and laws that are false on purpose.
- `theorems/core/finite_sets`, `double_sums` and `module_sums`: finite sets and sums over them.
- `theorems/categories/`: adjoint functors, the category of programs with an effect, and the Yoneda lemma with Cayley's theorem.
- Lean, with mathlib, was given more of the laws that we assume: functions, sums, matrices, lenses, arrays, modules and finite sets in one world, so x = y doesn't follow from those. Two laws of arrays changed for it.
  Of `standard/`, the laws of spikes, shifts and columns hold in that world too; the proofs of it in Lean come with the next version. `distance` and `distinct_powers` are not: for them a program looked for a contradiction, and found none. The laws of `lenses/processor` and of the new `categories/`
  were not given to Lean either.

**Prove**

- Eight laws of arrays are proved, by induction over lists: a size is a number from 0 on, what is read is a number, and where there is none, 0 is read.
- Twelve laws about shifts and powers of two are proved from two, which say what `shl` and `shr` give. One more known theorem is granted for it: 2^(a + b) = 2^a * 2^b.
- `byssus check FILE`, run inside the folder of the file, no longer lists laws of byssus's own library as rules that you wrote. With `--strict` it exited with 1 for them.

## 1.2.0

**Theorems**

- `theorems/` has 249 theories and 8,700 theorems, in 30,965 steps. 89 known theorems and one conjecture, Goldbach's above 4 * 10^18, are granted there. New besides what follows: series and finite sums of numbers, modules,
  primes in classes of remainders, and the ternary Goldbach theorem from the Riemann hypothesis for all characters, which is a hypothesis of that theorem and not assumed elsewhere.
- Lean, with mathlib, was given the laws about numbers and sums. `grh_ternary`, `grh_near` and `grh_classes` hold there only because their hypothesis is false in the world that Lean was given. So Lean doesn't check
  these three against their sources: we read those.
- `theorems/algebra/`: byssus's own programs on lists and terms are proved to do what they are for. The texts are read from `byssus/prelude/list.chyp` and `unify.chyp`, and a test compares them again.
  `list.turn`, `join`, `size`, `map`, `keep`, `fold`, `each`, `add`, `skip`, `at` and `take` end on every list, and give what the folds of the library give. So do seven programs that go down a term.
- **`list.sort` sorts.** It ends on every list, no item is lost or doubled, and the result is in order. That holds for any program that compares two items, if that program always ends and goes with the relation in question.
  If the relation is transitive, every item of the result may stand before every later one. `list.merge` keeps lists in order.
- `power` in `examples/basics`, by repeated squaring, gives x multiplied n times. All it asks of multiplying is that it is associative.
- These theorems are about the Chyp programs. Numbers in them have no upper end, and byssus's words have 64 bits. That a compiled program does the same is tested, not proved.
- `theorems/polynomials/`: one definition for what a kind of data is made of, 1 + X for numbers, 1 + A x X for lists, A + X x X for trees. Induction, recursion and "two loops are one loop" come with it for every such kind.
  Machines are maps between polynomials, and so are lenses: 22 laws that `worlds/` and `lenses/` assumed are theorems now.
- `theorems/categories/variable`: C[x]. A program with a name for its input is a program without, that gets the input as a pair. Nothing is assumed for it. `categories/names` does the same for any number of names.

**Prove**

- **`byssus check` of 1.1.0 and 1.0.0 still accepts false proofs, also with `--strict`. Don't rely on them: use this version.** Four ways to hide that nobody proved a rule of an imported file each gave "ok" to a proof of 0 = 1:
  a blank or a comment after its name, as in `rule(mine )`; a rule or a rewrite whose name ends in `_def`, which `simp` uses without being told; two statements that don't each begin a line, which were read as one; and a
  rewrite of two or more steps that is proved by itself. All four are refused now, and are tests. The native `byssus` had the second one.

- `byssus moves --to GOAL` says whether a proof still needs a law about what the boxes do, or only copying, erasing and definitions. It compares the two drawings in Selinger's graphical languages. Where they are the
  same drawing, `--finish` writes the steps that are left, and `byssus check` judges them like any other.
- More laws that `optimize` and `compile` use are proved: a sum without carries is an "or", x xor -1 is -1 - x, and "and" with a positive number. 37 files in `lib/derived/` prove laws of the library from fewer ones.
  For these the library uses four more granted theorems about the binary digits of whole numbers, all proved in Rocq's library.

**Optimize**

- It writes loops in functions that read memory, such as the whole of rapidhash, for keys of any length. Where the function also keeps registers on its own stack, it asks for a condition that only you can give, `--away`: no
  pointer that the function is given leads to that stack, however far a loop goes. The written file says that this was given, not proved. Loops that also store for the caller are still refused.
- Registers that the caller needs back are saved only on the way that uses them: in rapidhash, for keys over 112 bytes.

## 1.1.0

- **`byssus check` of 1.0.0 accepts false proofs, one of 0 = 1 among them. Don't rely on it: use this version.** `check` refuses steps that erase a program that it can't see end. 1.0.0 took some programs to end that
  never do: where several definitions call each other, it looked at one of them, and where a definition hides the next one in a value, such as its quoted name given to `list.map`, it didn't see the call. Both are repaired,
  and the false proofs that we know are tests now, such as `tests/zero_is_one/6-through-a-name.chyp`. Chyp accepts their steps too: what may be erased, only byssus looks at. The candidates rc9, rc10 and rc11 have the
  first mistake too, and we didn't try the older ones. That a program which `check` takes to end does end is tested on many programs, not proved.

**Run and build**

- `byssus run`, `check`, `draw`, `specialize` and `compile` take a `.py` file, in the small part of Python that `examples/from-python` translated before: functions, whole numbers, pairs, `if`, `while`,
  `for`, `break` and `print`. `compile` and `specialize` write the Chyp beside it. `moves`, `loop`, `mutate` and `discover` take Chyp only. Dividing by 0 stops the program, and so do
  sums and `<` with a pair. That a translation does what Python does is tested, not proved.
- `compile FILE NAME` makes a function that C calls of a file without a `main`, and says what it takes and gives.
- `compile` uses the rules of `optimize`: dividing by a number that is known is a product and shifts, `x % 8` is a mask, a loop ends with its own test. The sum of the digits of all numbers up to 2,000,000
  takes 12% of the time it took.
- The processor's flags are one wire, and there is one box for all jumps, so `compile` takes what `run` takes: a sum or a product whose overflow the program itself wants to know.
- An argument that does not fit in 64 bits has its own message, apart from a calculation that does not fit.
- A loop over the rows of an array, with `array.fold.rows`, is compiled to one flat loop, also when the rows have different lengths.
- `examples/primes` is a program that chooses which test for prime numbers to use, and proves what it chose. It rests on four granted theorems, in its own folder.
- The native program `byssus-linux-x86_64` checks proofs too: without Python, `byssus check FILE` checks a file with proofs, and `byssus specialize` checks the proof that it wrote. Importing the
  library takes 2% to 32% of the time, as the program read it when it was built. The file is larger: about 45 MB.

**Prove**

- `byssus optimize` takes `a / b` and `a % b` of two 32-bit numbers that are not known, signed or not. Before, it refused them.
- It finds the upper half of a product from the limits of both numbers, and does not test again whether a number is odd after a test that said so.
- `byssus check` refuses the false proofs that 1.0.0 took. Of definitions that call each other, each way round needs one that gets a smaller input, and a definition that hands on another one of them as a value is
  not known to end.
- 1.0.0 took other false proofs for true as well, because it only followed rules of some forms. What a rule or a definition erases has to end, and now it looks at all that is erased: also a box without
  an output, what stands beside another result or beside a box without a meaning, a rule that says so without `del`, and a program that `checked` runs. A box that another rule says what it is counts
  with what that rule says.
- It names more of what it assumes: a rule that erases a box without a meaning, when another rule is assumed about that box, and a rule that held on examples although one of its sides may never end.
- A rule can only say once what a new box is: what `quote.foo` is says what `foo` is too. If two rules do so, or if a box of Chyp itself gets another meaning, the report names one as assumed.
- The report names a law of the library too, if a file of the program says what one of its boxes is, or has another definition of it: the law was only tried about the library's own.
- The check of the native program refuses or names the same false rules, or refuses more. It also names the rules that a proof rests on and that were only tried, as the part in Python does.
- Without Python, `byssus check` no longer accepts `examples/regex/meaning_proof.chyp`: it uses a rule that holds only for programs that end, and the native program can't check that.
- A box without an output runs, as any other: `f = copy ; leave * id`, where `leave = stop ; del`, stops. `compile` refuses such a program, where it left `leave` out without a word.
- `byssus check` tries each rule on inputs that grow, up to lists of 40 items, and shows a small input for a rule that is false.
- 46 laws about lists and strings of any length are rules that you can use: `lib/list_laws.chyp` and `lib/string_laws.chyp`. They follow from one induction, which is assumed and tested.
- Fewer laws of our own are assumed about words, flags, memory and bytes: 598 in `machine/` and `x86/`, where 1.0.0 has 667. The others are proved from small laws about whole numbers.
- The order of bytes in memory is a layer of its own, and only one line in `x86/` says that x86-64 puts the low byte first.
- The library uses its first granted theorem: a whole number is known by its binary digits. It is in `granted/digits.chyp`, and two laws about turning bytes round are proved with it. It is about whole numbers, not
  about words or a processor. Nothing that is run or compiled reads it.
- `theorems/` has 217 theories and 5,440 theorems, in 22,602 steps. New: real numbers, limits of sequences, that there are infinitely many primes, where the sum of 1/p over the primes gets to a given number (after
  Mertens), a sieve, and any two programming languages: if each can be translated into the other and the original can be read back, they are isomorphic.
  Each law about numbers there that mathlib can state was given to Lean: it proves 1,602 of them, in 52 theories. The README there names the five that it doesn't.
- 79 known theorems and one conjecture, Goldbach's above 4 * 10^18, are granted there.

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
