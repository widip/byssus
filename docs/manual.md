# The byssus manual

Start with the [README](../README.md). Paths are from the root of the repository.

Programs written as [chyp](https://github.com/akissinger/chyp) string diagrams, in
plain `.chyp` files: a Python runtime, a supercompiler that is itself a chyp
program, and chyp proofs that what the supercompiler produces is right.

    pip install .
    byssus new my-program          # a directory with the prelude, an example and AGENTS.md
    byssus check my-program        # errors, proofs, and what is taken on trust
    byssus moves FILE NAME         # a proof as a diagram, and the rules that fit it; --page to choose them with the mouse
    byssus draw FILE NAME          # a definition as SVG, or a page with a picture of every step of a proof
    byssus draw FILE NAME --in center       # the same in one of Selinger's graphical languages, see "Graphical languages"
    byssus run my-program/hello.chyp scale n.3 n.4                # n.13
    byssus specialize examples/basics/power.chyp power n.5 --as power5

A whole program, with a `main`, runs from its directory. It needs only the files of the program: no `lib/`, no build step.

    byssus run search -n 'fn\s+[a-z_]+\(' src      # search/ has the .chyp files; the rest is for the program
    byssus run todo.chyp -- buy some bread         # one file; its arguments come after --
    byssus run --release search -n TODO .          # specialized first, see "Releases"

A hello world, for `byssus run hello_world.chyp --`:

    import lib.io
    gen s.hello_world : 0 -> 1
    def main = no.arguments ; s.hello_world * id ; put.text ; exit.zero

Agents should read `AGENTS.md`, which `byssus new` puts in the directory. It has the boxes for `main`, printing and reading next to their C. Programs with text, files and arguments are in
[Apps](#apps-strings-files-and-other-programs). `check` leaves out the files in `lib/` that are as byssus ships them, which take a minute; `--lib` checks them too.

Inputs are diagrams too, in chyp's own syntax, and so is what `run` prints. So an answer can be the next input:

    byssus run examples/basics/power.chyp power n.5 n.3                      # n.243
    byssus run examples/basics/power.chyp power 'n.5 * n.3'                  # the same: two wires, two inputs
    byssus run examples/basics/lists.chyp map quote.step 'n.1 * (n.2 * n.0 ; cons) ; cons'
                                                                              # n.1 * (n.4 * n.0 ; cons) ; cons

`n.m5` is minus 5, `s.red` the symbol red, `quote.step` the program `step`, `n.2 * n.3 ; cons` a pair, and a list is
pairs that end in `n.0`. An input may use any box and definition of the file, as long as no wire comes in, and needs
no `gen`. `optimize` and `equal` take plain numbers, also for the arguments of a whole program.

A program directory has your programs at the top and copies of byssus's own chyp
files in `lib/`:

    power.chyp            your program
    power5.chyp           what byssus made from it
    power5_proof.chyp     and the proof
    lib/                  run.chyp, laws.chyp, process.chyp, ...
    lib/x86/              everything about x86-64: instructions, how to pick them, how to optimize

Every import is seen from the folder of the file that you check, as in Chyp itself:
`import lib.laws`, also between the files in `lib/`. So Chyp's own editor finds
everything when you open a program, but not when you open a file inside `lib/`.
byssus can check those too. A directory whose `lib/` was made before there was a
`lib/x86/` needs a new `lib/` from `byssus new`
before `optimize`, `execute` or `compile` work there.

## What a proof rests on

A `rule` is an axiom. `byssus check` runs both sides of it on about 2,000 inputs and refuses it if they differ, but that is a test: a rule can be false on
an input that wasn't tried, and then it proves anything. The inputs grow up to lists and trees of 40 items, and for a false rule `check` looks for a small
input and shows that one. So for a proof that uses such a rule of yours, the answer has one more line:

    ok   j_proof.chyp  (1 of 1 proofs hold; 3 rules tried by running them)
         only if these rules hold, which were tried on examples and are not proved: bad

`--strict` also exits with 1 then, and when a rule can't be run at all (`assumes: ...`). The rules of byssus's own library are on trust too and are not
in that line; `byssus laws` counts them. A rule without inputs, such as `n.5 * n.2 ; mod = n.1`, is worked out, so nothing is left to trust but the runtime.

## Laws that a program must keep

When an agent changes a program, `byssus laws DIR` says whether it still does what people asked for. The directory has, next to the program:

- `laws.chyp`: imports the program and says the laws, as rules without proofs. For a sort: `rule sort_ordered : sort ; ordered = del ; n.1`.
- `given.chyp`, if needed: the definitions that the laws use, such as `ordered`, and what is taken on trust.
- `proof.chyp`: a `rewrite` or a `theorem` for each law, with the same name and the same sides. Nobody has to read it.

The last line is `PROVED  all 2 laws, ...  (seal 92735213a84fea2d)`, or `NOT PROVED` with the reasons above it. The seal is made of what people
have to read. `byssus laws DIR --seal 92735213a84fea2d` refuses any other laws, so keep it where the author of the program can't write. A proof that
assumes something itself, imports `laws.chyp`, or gives a box of the laws another meaning is refused. The laws are about the diagrams: that the
native program does the same is tested, not proved.

## Drawing

    byssus draw power.chyp power.step -o step.svg
    byssus draw power5_proof.chyp power5_def -o proof.html

The first draws a `def` or `let`. The second is a page with one diagram for each step of a proof, and marks the boxes that
the step put there. A proof that rewrites both sides until they meet is shown as one walk from left to right.

## Testing the tests

    byssus mutate power.chyp --test 'pytest -x -q'

breaks `power.chyp` on purpose, one small change at a time, and runs the tests in a copy of the directory
for each of them. The file itself is not touched. A change is another box (`sub` for `add`, `snd` for `fst`),
another number, symbol or quoted program, two wires crossed, the branches of an `ite` in the other order, or a step left out.
Each is a program that still fits together. The tests are any command that fails when something is wrong; without `--test` it is
`byssus check .`, which is right for files of rules and proofs. With more than one `--test`, the next is only
run when the one before notices nothing, so give the quickest first.

At the end it lists what nobody noticed, in two groups:

- the definition gives another answer for an input that is shown, or the rule is false: a test is missing;
- no difference was found on a few hundred inputs. Often it means the same, such as `n.0 * n.5 ; add` with its wires crossed. Look at these yourself.

`--only NAME` changes one def, let or rule, `--sample 50` tries 50 changes picked at random, `--list` only lists them,
and `--json` is for programs. The exit status is 1 when something was not noticed. A test run that takes more than four times
as long as normal (and 10 seconds) counts as noticed, since the change may never end. Each run gets at most 4 GB of memory.

Mistakes about machine numbers show at the edges of a word. `lib/machine/edges.chyp` has them for words of any size: `word.edges.all` gives a list of numbers
that fit in n bits, those next to the edges of 8, 16, 32, ... bits too, and `word.beyond` the first ones that don't. `lib/x86/edges.chyp` puts in the size of a
register (`x86.edges`, `x86.beyond`). The tests of byssus take them from there, with `tests/edges.py`.

## Using a program from Python

    from byssus import chyp

    @chyp('power.chyp')
    def power(n: int, x: int) -> int:
        return x**n

    @chyp('power.chyp', 'power', n=5)
    def power5(n: int, x: int) -> int:
        return x**n

    power(5, 3) == power5(3) == 243

The path is relative to the Python file. The definition has the function's name
unless a second argument names it. The body says the same in Python,
and the number of parameters must match. The chyp definition is what runs. With
`BYSSUS_BACKEND=both`, or inside `with byssus.backend('both'):`, every call runs
both and raises an error where the answers differ: use that in tests. Fixing the first parameters (`n=5`) specializes the
program when the function is defined. Values are integers, strings (symbols),
pairs and lists. Annotations are not checked, and neither are proofs: that is
what `byssus check` is for.

## Kinds of categories

`lib/category/` has one folder for each kind of category that Chyp programs live in, after Peter Selinger's
[survey of graphical languages](https://arxiv.org/abs/0908.3347):

| Folder | In the survey | What it has |
|---|---|---|
| `symmetric/` | 3.5, symmetric monoidal | boxes in a row, side by side, and crossing wires. No rules: Chyp's drawings know this already, so each axiom is proved by `refl` |
| `products/` | 6.1 products, 6.6 cartesian center | copying and erasing a wire (`comonoid.chyp`), which boxes can be copied and which can be erased (`functions.chyp`), and pairs (`pair.chyp`) |
| `traced/` | 6.4 traced products | `fixpoint.chyp`. Drawings in Chyp have no loops, so a loop is a program that gets itself. `turned.chyp`: a loop with its test at the end |
| `numbers/` | not there | counting: `induction.chyp`, the order of whole numbers (`order.chyp`), and laws of counted loops (`counting.chyp`, `counting_laws.chyp`), for numbers of any size. `counted_laws.chyp`: the loop that makes, folds and scans arrays (`lib/machine/counted.chyp`) is one of them, and a pure `while`. `lib/machine/limits.chyp` has two for 64 bits. `ranges.chyp`: bounds of sums, differences and products of whole numbers with a sign, and `twos.chyp`: two's complement as arithmetic, both proved from the laws of whole numbers. `lib/machine/word.chyp` says what that means for n bits, with n as a wire, and `lib/x86/arithmetic/never.chyp` for the 64 bits of a register. `parts.chyp`: two digits of any base joined into a number, with the order in which they are written as a wire. `lib/machine/bytes.chyp` reads and writes words of 2, 4 and 8 bytes in either order, over a memory of single bytes, and `lib/x86/memory/order.chyp` is the one place that says x86 puts the low byte first |
| `lens/` | not there | reading and replacing one part of a whole, for the two parts of a pair and a word in memory |

The other kinds in the survey don't describe these programs: wires that turn back (section 4) and drawings that can be
mirrored (section 7) would need programs that run backwards.

### Graphical languages

`byssus draw FILE NAME --in LANGUAGE` draws a definition, or both sides of a rule, as the survey does, and says of a rule whether both sides are the same drawing there.

| `--in` | In the survey | In "Programs as Diagrams" | Two drawings are the same when |
|---|---|---|---|
| `symmetric` | 3.5 | the monoidal category C (1.3, 1.5) | they have the same boxes, joined in the same way. `copy` and `del` are boxes like any other |
| `center` | 6.6 | C with data services (1.2) | also after moving, joining and leaving out dots |
| `products` | 6.1 | C with a bead, the cartesian functions (1.4) | also after moving any box through the dots. It refuses a box without laws that it can be copied and erased, such as `run` |
| `computer` | 6.6 | the monoidal computer (2.5) | also after moving a box through the dots that its laws allow: `run` through copying, not through erasing. The bead of the book marks a box that goes through both |
| `loops` | 6.4 | has no name there | they have the same boxes, joined in the same way. A wire is a place in the program, a test has two ways out (yes on top), and the loop is a wire that goes back |

The laws are those of the file and of `lib/laws.chyp`, without those that `check` refuses because a box may never end. "The same drawing" is worked out by the drawing program and tested, not proved; `byssus check` says what is proved. Chyp's own diagrams have no loops, so
`loops` reads them off the definitions: each box is one definition, up to its last step. A call that is not the last step stays inside its box.
`byssus moves FILE NAME --to DIAGRAM` uses `center` and `computer`, with the definitions opened: it says whether a proof still needs a law about what the boxes do, or only laws that copy and erase,
and puts the moves that reach the drawing of the goal first. With `--finish` it writes the steps of the second kind by itself.
The first wire is on top, as in Chyp; the survey has it at the bottom. Every wire goes from left to right, so only `loops` has the survey's arrows. The survey's black corners, which tell a box
from its mirror image, are left out: no box is mirrored here.

`import lib.laws` brings `products/` and the laws of the next section with it. `unpair`, which is `copy ; fst * snd`, opens a pair; `unpair_cons` in `pair.chyp` says that this undoes `cons`. Other diagrams that many files need are in `lib/machine/common.chyp`: `branch`, which is `ite * id ; run`, chooses one of two programs and runs it, and its laws are in `lib/machine/common_laws.chyp`.

## Pure and machine

The boxes come in two groups. `lib/run.chyp` has the boxes of both, and `lib/laws.chyp` the laws of both.

| | `lib/pure/`: the monoidal computer of "Programs as Diagrams" | `lib/machine/`: what the processor adds |
|---|---|---|
| boxes | copying, erasing, pairs, `run`, `pev`, `comp` | `ite`, `eq`, `lt`, `pairp`, `n.0`, `add`, `sub`, `mul`, `div`, `mod` |
| yes and no | the programs that pick the first and the second of two inputs (`pure.yes`, `pure.no`) | a whole number: 0 is no |
| choosing | `pure.ite` is `run` | the box `ite`, a `cmov` or a jump |
| numbers | 0 is (yes . nothing), n + 1 is (no . n) | 64 bits in a register |
| loops | `pure.induct`, `pure.recur`, `pure.search`, `pure.while`, all from one fixpoint | `lib/loops.chyp` |
| laws | proved from what programs look like (`texts.chyp`) and what pairs do | assumed, and run on examples (`laws.chyp`). `cuts.chyp`: cutting numbers to n bits |

`lib/machine/meaning.chyp` connects them. It proves that the machine's `ite` is the pure one after its question is turned into a
program (`ite_is_run`), and that `to.machine` takes the pure 0 to `n.0` and one more to `add` 1. That `to.pure` goes back, and that both sides add and
multiply alike, is only tested. Programs use the machine's boxes, because the pure numbers are slow: 5 is a pair in a pair, five times.

In `lib/pure/`, `texts.chyp` says what programs look like and what `run` does with each kind of text. `run_pev`, `run_comp`, and that
`pev` and `comp` can be copied and erased, are proved from it, as in section 2.2.2 of the book. Each file there imports the one before it:
`texts`, `fixpoint`, `choice`, `numbers`, `again`, `type_number`, `induction`, `recursion`, `arithmetic`, `search`, `loops`.

## Is a compiler made from its source?

A compiler that is written in its own language can add something that its source does not say, and add it again each time it compiles itself
(Ken Thompson, "Reflections on Trusting Trust", 1984). David A. Wheeler's [double-compiling](https://arxiv.org/abs/1004.5534) finds that: another
compiler compiles the source, and the result compiles the source once more. `lib/double_compiling.chyp` has it as boxes:

| box | |
|---|---|
| `compile.twice` | another compiler, the source -> the compiler that the source describes |
| `compile.same` | a compiler, another one, the source -> 1 if the first is what the source describes, or 0 |

The theorem `double_compiling` holds for any compiler. It assumes one thing: that the other compiler is right about this one source.
Its programs may look quite different. `examples/interpreter/compiler.chyp` is a small compiler that compiles itself, and `double.chyp` tries it:

    byssus run examples/interpreter/double.chyp is.made.from.source clean        # n.1

`tests/test_double_compiling.py` also tries a compiler that keeps itself, which gets 0, and rebuilds the compiler with a native program.

This does not check byssus itself. The Python runtime and native programs both use the same Python code to read `.chyp` files, so
a change hidden in there would not be found. `compile` reads its assembly back, but the reader is written in the same Python.

## Programs that never end

`f ; del = del` says that f ends on every input: erasing its result is then the same as never running it. For a program that never
ends it is wrong, and even proves 0 = 1: with `def forever = forever ; id * n.1 ; add`, the difference of two copies of `forever` is both 0 and 1.
So `byssus check` refuses such a rule if f is not known to end:

    zero.chyp:7: rule drop_forever erases forever, which is not known to end: it calls itself, and its input is not seen to get smaller

A recursion is known to end when each call to itself gets a smaller input: a part of a pair, a number above 0 made smaller, or a count that
goes up to a fixed number. `follow.py` (in Chyp: `lib/compiler/follow.chyp`) looks for that without running anything, so it can be too
careful. `power` is not known to end, for a good reason: `power(-1, 2)` runs forever. The same goes for a program that can reach `stop`, and
for one that runs a program from its input, such as `run` itself. Say which program it is, and the rule is accepted:

    rule ends : quote.formula * id ; run ; del = del

The induction rules run a program on one side only, so a step with them has to name its programs in the same way. `check` finds
such rules by giving them a program that stops, whatever their names are. `run_ite` runs both
programs that an `ite` chooses from, before it takes one answer. With programs that are not known to end, it may only be used on
the way: `check` refuses a step that erases the answer that isn't taken, and a theorem of which one side runs both programs. The
book has the same two ways to choose, and says that they are different ("Divergence and lazy branching", in the TeX source).

`run`, `compile` and `specialize` go by the same rule: a program whose result is erased runs, unless it is known to end.

## Induction

`lib/category/numbers/induction.chyp` has two rules for equations that hold for every n, or for every list, such as
2 * (1 + 2 + ... + n) = n * (n + 1) in `examples/basics/sum_proof.chyp`. A recursion has only one solution: if h(0) = k(0), and
both h(m + 1) = g(m . h(m)) and k(m + 1) = g(m . k(m)), then h = k. Chyp's rules are equations and have no "if", so the rule asks at one place m:

    h(n) = ite (h(0) = k(0), and both satisfy it at m; k(n); h(n))

A program finds m, the first place where one of them does not. To use the rule, write h, k and g as programs, and prove both equations
for every m. They then hold for this m too, the test becomes 1, and h(n) = k(n) is left. `induction_list` does the same along a list:
h(a . rest) = g(a . (rest . h(rest))).

The two rules are not proved, but run on random programs in `tests/test_induction.py`. They are for recursions that go down by 1 or along
a list: not for `power`, which halves n, nor for loops that change another input on the way. n below 0 counts as 0 (the box `nat`).

## Optimizing assembly

    byssus optimize power.s power 5 --as power5

reads a function that `gcc -S` wrote for x86-64, fixes its first argument to 5,
and rewrites its diagram with chyp rules until none applies. `examples/assembly`
has the files: `power.s` came from `gcc -O0`, and about 600 rewrites turn it into three
multiplications.

| file | |
|---|---|
| `power.chyp` | the assembly as a diagram: every register is a wire, every instruction a box |
| `power5.chyp` | the diagram after the rewrites |
| `power5_proof.chyp` | every rewrite, ending in `power5 = n.5 * id ; power`, checked by the chyp kernel |
| `power5.s` | the optimized assembly |

Which register holds a value is not in the diagram: moving a value to another
register only draws its wire elsewhere, so the rules already remove those moves.
A whole program can be specialized too, when some of its command line arguments are known:

    byssus optimize power.chyp main 5 id --as power5

writes `build/power5`, which takes one argument, and `./build/power5 3` prints 243, as `./build/power 5 3` does. `id` stands for an argument that is still free. `main` has to read its
arguments with `no.arguments`, `one.argument` or `two.arguments`. What comes after that is specialized as with `byssus specialize`, and `build/power5_power_proof.chyp` proves
`power5_power = n.5 * id ; power`. That the shorter `main` reads the arguments that are left as the old one did is taken on trust.

Which instruction does what is in `lib/x86/pick.chyp`, with one rule for each, such as
`x86_mul64 = sw ; x86.imulq ; answer`. Without a rule for a box, no assembly is written.
Registers are chosen when the assembly is written, in `x86/placing.py`, which `compile` uses too. `x86/emit.py` tries 1,000
choices and keeps the one with the fewest instructions in loops. When the nine registers that a C function may use are not
enough, it also takes the six that it has to give back (`pushq` at the start, `popq` before each `ret`), and then
places on the stack, below `rsp`. Code that does not leave those 128 bytes alone, such as a kernel's, can't use such a function.

Most rules simplify, and the first one that matches is used. The rules in
`x86/arithmetic/widen.chyp` do not simplify by themselves, but make room for others: they are
tried at every place where they match, and the cheapest diagram is kept.

    byssus discover lib/x86/registers/width.chyp --as found

finds new rules. Where the left sides of two rules can share a box, both apply to one
diagram; if the results differ after simplifying, that is a new equation. The way
from one to the other is its proof, and the chyp kernel checks it.
`x86/registers/found.chyp` was made this way. Run it again after changing `x86/registers/width.chyp`. Its 480 rules
are not used unless you take the `#` away in front of `import lib.x86.registers.found` in `lib/x86/optimize.chyp`:
of six functions from `gcc -O0` they made one shorter (`isqrt`), and most took longer. The few rules that `isqrt` needs
are now in `x86/registers/sums.chyp`, which is always used.

    byssus discover lib/x86/registers/width.chyp --orders

writes nothing and lists the overlaps where it matters which of the two rules goes first, with both
results. In `x86/registers/width.chyp` that is 935 of 2222. It looks only at pairs that share one box, without the
rules about `copy` and `del`, and only at the rules of that file: the optimizer has others too. Rules
that can be applied forever, such as those that swap the inputs of a sum, are reported as that.

A loop that only uses the last 32 bits of an input does not need the rest cut off.
That is proved by going round once with and without the cut. It uses the law
`run_ite`: running the program that a test picks is the same as running both and
picking a result.

Without `5`, nothing is known and the loop stays:

```
byssus optimize power.s power --as fast
```

`fast.chyp` then has one small diagram for the loop (`fast_loop1`) and two for
each test (`fast_then1`, `fast_else1`, ...), and `fast_proof.chyp` proves each of
them equal to the code it came from, ending in `fast = power`.

Code can read memory through a pointer, such as a hash function does. `optimize` finds out which arguments are pointers. Where
it does not, name them with `--pointer`:

    byssus optimize clang.s hash 16 --pointer 2 --as hash16

`hash16` is then the hash of 16 bytes. Its diagram has the memory as first input.
The theorem, `hash16 = id * n.16 * x86_apart ; hash`, assumes with `x86_apart` that
what the pointer reads is not on the function's own stack.

With `id` in place of `16`, the length stays unknown, and tests on it stay in the assembly. Loops in functions that read memory are still refused.

    byssus equal gcc.s nano clang.s nano 16 --pointer 2 --as same

proves that two assembly functions give the same answers: both are rewritten until
their diagrams are the same. If they stay different, it says so, which does not
mean that the functions differ. `examples/rapidhash` has the files. It compares the answer and, if one of them stores, the
memory. A function that does not give back the stack pointer, `rbx`, `rbp` or `r12` to `r15` as they were is refused. Whether
one of them stops the processor, by dividing by 0 or by using an address where nothing is, is not part of the proof.

### Which processor

Without an option, the assembly runs on every x86-64 processor. Rotations, `bswap`, `bts`, `adc` and the like are there from the start.
Newer processors have more instructions, and an old one stops the program when it meets them. So they are only written when you ask:

    byssus optimize bits.s f 7 --march x86-64-v3

| `--march` | more instructions | processors |
|---|---|---|
| `x86-64` | | all |
| `x86-64-v2` | `popcnt` | from about 2009 |
| `x86-64-v3` | `andn`, `blsr`, `blsi`, `blsmsk`, `tzcnt`, `lzcnt` | from about 2013 (Intel) and 2015 (AMD) |

What is found, as C: `x << 13 | x >> 51`, `x | 1ul << n`, `x & x - 1`, `s = a + b; c = s < a`, sums and comparisons of `unsigned __int128`, and the
well-known ways to count bits and to turn bytes around with masks. Not found: a loop that counts bits, turning bytes around with eight shifts,
rotations by an unknown number, sums of more than 128 bits, and a sum with carry that goes round a loop.

### Functions that store through pointers

A function that stores is a diagram with the memory as first input and as output. Two pointers may lead to the same place, as in C,
and the new function does the same there too:

    byssus optimize c.s twice_add --void --as fast

For `*a = *a + *b; *a = *a + *b;` this loads `*b` twice, because `b` may be `a`. `--void` says that the function returns nothing.
The theorem holds for all pointers, and nothing is assumed about them:

    fast = x86_memory * x86_apart * x86_apart ; twice_add

`x86_apart` gives back any address outside the function's own stack as it is, and `x86_memory` does nothing to a memory.

A caller who knows that two pointers have nothing in common says so with a box in front of the function:

    byssus optimize c.s twice_add 'id * id * n.8 ; x86_places' --void --as fast

`x86_places` takes two pointers and a number of bytes, and gives the pointers if that many bytes at each have none in common.
Otherwise it gives other places, which are apart. It is a program in `x86/memory/overlap.chyp`, and `x86_places3` is the same for three.
So the theorem has nothing assumed here either. It is about the function with that box in front of it:

    fast = x86_memory * id * n.8 * id ; id * id * sw ; id * x86_places ; twice_add

The code is then as short as what gfortran writes, because Fortran always supposes this:

    movq (%rsi), %rax
    addq %rax, %rax
    addq %rax, (%rdi)
    ret

`equal` takes the same boxes. Without one, it does not find C's code equal to Fortran's, since they do differ where `a` is `b`. With
it, it proves that they are:

    byssus equal c.s twice_add f.s twice_add 'id * id * n.8 ; x86_places' --void --as same



The rules about memory ask first whether the bytes are apart, `load_past` is `ite (are they apart?, load before the store, load after it)`,
and the proof answers that for the places at hand. These rules are tested, also near their own numbers, and not proved. To find a proof,
`optimize` treats every pointer as a box of its own. At the end it writes the proof again with a wire for each (`wires.py`).

A store that writes back what is already there goes away: a function that changes two numbers' places twice becomes `ret`. What a
function leaves on its own stack goes away as well, through the box `x86_kept`.

Stores of 1, 2, 4 and 8 bytes work, at a known distance from a pointer or an unknown one. Loops and tests that stay are not supported in
a function that stores. Of the vector instructions, those in `x86/vector/instructions.chyp` work. An unknown number that is added to the stack pointer is taken to stay inside the function's own stack.

### Memory optimizations, compared with MLIR

| in MLIR | here |
|---|---|
| `one-shot-bufferize`: change an array in its own memory | when the count of its users is 1, while the program runs |
| `ownership-based-buffer-deallocation`, `optimize-allocation-liveness` | the compiler finds the last use, `heap.drop` and `heap.array.drop` |
| `buffer-hoisting`, `buffer-loop-hoisting` | not needed as a pass: a loop gets back the memory that it gave up in the round before |
| `sroa`, `mem2reg`, `promote-buffers-to-stack` | the stack of an assembly function; arrays of up to 4 numbers |
| `affine-scalrep`: load what was just stored, load once, drop stores that are overwritten | `x86/memory/optimize.chyp`, `x86/memory/overlap.chyp` |
| storing back what was read (`vector.transfer_write`) | `store_back` in `x86/memory/overlap.chyp` |
| `affine-loop-fusion`, one loop feeding another | an array is a program for one number until it is stored |
| `affine-loop-fusion`, two loops over the same array | not done |
| a sum kept in a register while a loop runs (`loop-invariant-subset-hoisting`) | in Chyp programs always; not in loops of assembly that write to memory |
| `static-memory-planner`, `normalize-memrefs`, `affine-data-copy-generate` | not done: they need sizes known while compiling, or more than one dimension |

### Choices, minimum and maximum, and known ranges

`optimize` also uses what must be true of a value. These patterns are in LLVM's MLIR (its `arith` dialect); here they are chyp rules:

- **The same test twice.** `p ? (p ? a : b) : c` is `p ? a : c` (`x86/flags/choices.chyp`). A choice between the two numbers
  it compares is a minimum or a maximum, and the minimum with 17 of a number that is at most 16 is the number itself.
- **Known ranges** (`x86/flags/ranges.chyp`). `x & 15` is from 0 to 15, so `(x & 15) < 20` is decided, and cutting it to 8 bits does nothing.
- **What a test has shown** (`x86/flags/paths.chyp`). Behind `if (n < 17)`, n is less than 17, so a second test `n < 20` there
  goes away. MLIR's own range rules do not use tests.
- **Odd or even** (`x86/flags/parity.chyp`). Behind `if (n & 1)`, the same test goes away, and so does `n == 0`: an odd n is not 0. If a loop
  starts with such a test, its first round is written apart, once, without it. That holds until the next test, for a value of 64 bits.

No range is assumed. Python suggests one, and the proof shows it again box by box: `x86_between (x, lo, hi) = 1` says that x is
a number from `lo` to `hi`, and a rule that needs a range asks for it first, `ite (is it in the range?, short way, as before)`.
In a branch, x becomes `x86_when_less (x, c)`: x if `x < c`, and otherwise a number that is less than c. Where the test is true
that is x, so `path_less` may put it there, and its range is known without looking at the test. In the assembly it is x again.

The rules are proved in `x86/flags/derived/ranges.chyp`, from the laws of whole numbers and of two's complement for words of any size
(`category/numbers/bounds.chyp`, `machine/bounds.chyp`, `machine/results.chyp`). The size of a register comes in as `x86.word` (`x86/word.chyp`).
Some small laws stay assumed, such as "if a <= b and b <= c, then a <= c": z3 proves those about whole numbers, and those about digits are tried on many
numbers (`tests/test_word.py`). Ranges are only followed inside a loop's body or a function, not from one round of a loop to the next, and there
is no option yet to say that an argument is in a range: test it in the function.

### The same code at two levels

The two files can be the same C code at two levels:

    byssus equal O0.s hash O3.s hash 16 --pointer 2 --as same --back

`same.chyp` rewrites both down to one diagram. With `--back`, `same_back.chyp` has the
whole way from the second function to the first: down to that diagram, and then the
first one's rewrites backwards, each checked by the chyp kernel as `by -rule`. A step that
opens a definition with many loose wires is a lemma first, because backwards the kernel
would try those wires in every order.

Tables of the file, such as the constants of rapidhash at `-O0`, are put in the
memory that both functions are given (`same_data.chyp`). Long code is cut into
definitions of 16 instructions, so that each one is opened when what came before is
already simple. A multiplication that the compiler
turned into shifts and sums (`7 * x = 8 * x - x`) is joined again by `x86/arithmetic/multiples.chyp`. `x86/shift/equal.chyp` has
rules that only `equal` uses, for the same in 32 bits and for sums written as `or`
(`100 * x + 3 = 100 * x | 3`).

Vector code can be one of the two. A 16-byte register is two wires, a 32-byte one
four, so `pxor` is two `x86_xor` side by side, and a shuffle is only crossing
wires (`x86/vector/instructions.chyp`). There is no vector instruction for a 128-bit product. When
one function gets its products from 32-bit ones, `equal` opens those of the
other in the same way, with `x86/arithmetic/digits.chyp`. These proofs are large.

In `power.chyp` a piece of code reads like the assembly it came from:

    def power_line17 = at.line17 ; movq.m8_rbp.rax ; imulq.m32_rbp.rax ; movq.rax.m8_rbp ; go.L3

Between two boxes run 18 wires: the 16 registers, one with all the flags, and
memory. Each box connects its operands to one entry of the files in `lib/x86/`, which
say what `imulq`, `addl`, ... compute:

    def x86.addl = both_l ; (x86_add32 ; partly) * id ; write_l

`tests/test_instructions.py` compares every such entry, flags included, with the
processor it runs on.
`at.X` and `go.X` bundle the registers that the next piece needs. The function
itself is `sysv_args2 ; enter.power ; sysv_result`: `x86/control/sysv.chyp` says which
registers hold the arguments and the result.

The optimization rules are in the folder of the group they are about, one file for each kind. `x86/optimize.chyp`
imports them in the order they are tried:

| file | for example |
|---|---|
| `x86/memory/optimize.chyp` | loading what was just stored gives the stored value |
| `x86/registers/width.chyp` | cutting to 32 bits twice is cutting once |
| `x86/arithmetic/optimize.chyp` | multiplying by 1 does nothing |
| `x86/arithmetic/multiples.chyp` | `4*x + 3*x + x` is `8*x`, all proved from four laws of whole numbers |
| `x86/shift/equal.chyp` | only for `equal`: 32-bit shifts |
| `x86/logical/equal.chyp` | only for `equal`: `or` that is a sum |
| `x86/arithmetic/division.chyp` | dividing by a known number with a product and shifts (proved in `x86/arithmetic/derived/`) |
| `x86/arithmetic/floor.chyp` | the same for `compile`, where `div` rounds down and `mod` is never below 0 |
| `x86/arithmetic/division32.chyp` | dividing 32-bit numbers by a number that is not known, with `idivl` and `divl`, which are faster than `idivq` and `divq` |
| `x86/arithmetic/multiple.chyp` | whether a known number divides `x`, with one product and one comparison (proved in `x86/arithmetic/derived/`) |
| `x86/registers/sums.chyp` | cutting to 32 bits inside a sum of which only 32 bits count |
| `x86/memory/overlap.chyp` | a load does not see a store to another place, and boxes that say that places are apart |
| `x86/flags/laws.chyp` | what each condition says after each kind of instruction (proved in `x86/flags/derived/laws.chyp`, from `machine/derived/flags.chyp` for words of any size) |
| `x86/flags/tests.chyp` | choices that are already made |
| `x86/flags/choices.chyp` | the same test twice, minimum and maximum |
| `x86/flags/ranges.chyp` | tests, cuts and masks that a known range makes needless (proved in `x86/flags/derived/`) |
| `x86/flags/paths.chyp` | what a test has shown, in its branches (proved in `x86/flags/derived/paths.chyp`, from `machine/derived/branches.chyp` for any test) |
| `x86/flags/parity.chyp` | the same for a test of the last bit (proved in `x86/flags/derived/parity.chyp`, from `machine/derived/parity.chyp` for words of any size and `category/numbers/odd.chyp` for whole numbers) |
| `x86/vector/lanes.chyp` | taking a lane out of two that were just joined |
| `x86/arithmetic/sums.chyp` | sums in any order are equal |
| `x86/arithmetic/digits.chyp` | a 64-bit product from four 32-bit ones (only for `equal`) |
| `x86/shift/optimize.chyp` | `x << 13 \| x >> 51` is a rotation, and with two numbers `shld` |
| `x86/bit/optimize.chyp` | setting, clearing, turning and testing one bit |
| `x86/transfer/optimize.chyp` | the bytes in the opposite order (`bswap`) |
| `x86/arithmetic/carry.chyp` | the carry of a sum, and sums, differences and comparisons of 128 bits (`adc`, `sbb`) |
| `x86/bit/count.chyp` | counting bits (`popcnt`, only from `--march x86-64-v2` on) |
| `x86/bmi/optimize.chyp` | the lowest bit, and `~a & b` (only with `--march x86-64-v3`) |
| `x86/registers/found.chyp` | rules that `discover` combined from the others (switched off, see above) |
| `x86/memory/pointers.chyp` | what the pointer reads is not on the stack |
| `x86/memory/laws.chyp` | the laws of loads and stores, for any address (used in proofs, not tried by itself) |
| `x86/memory/places.chyp` | reading and writing one place in memory, for any address and size (used in proofs, not tried by itself) |
| `x86/arithmetic/products.chyp` | the two halves of a 128-bit product |
| `x86/logical/optimize.chyp`, `same.chyp` | a value xor itself is 0, also with other values in between (`x ^ y ^ x` is `y`); a value and itself is that value |

Many of these rules are proved, as `rewrite`s, from general laws: that the boxes can be copied and erased (`category/products/`, `x86/copying.chyp`), how numbers are
cut to n bits (`machine/cuts.chyp`), and how one place in memory is read and written (`x86/memory/places.chyp`). `tests/test_general_laws.py` asks z3 about the last two.
The rules that are still `rule`s are assumed. A program that imports a file does not read the steps of its proofs until it needs them.

`x86/arithmetic/multiples.chyp` and `x86/arithmetic/division.chyp` came from comparing byssus's assembly with what gcc and clang `-O3` make of it.
A division rule holds for all inputs because it asks first whether the numbers fit:
`ite (x86_fits_div (d, m, s), x*m >> (64+s), x / d)`. Python only suggests `m` and `s`, and the
proof runs the test. The rules in `x86/arithmetic/division.chyp` are proved in
`x86/arithmetic/derived/division.chyp`: `category/numbers/derived/quotients.chyp` has the reason for numbers of any size, `machine/derived/division.chyp`, `signed.chyp` and
`shifted.chyp` take it to words of n bits, and `x86.word` puts in the size of a register. Small laws about whole numbers and their digits stay assumed (`tests/test_word.py`).
`compile` divides by known numbers in the same way, with the four rules of `x86/arithmetic/floor.chyp`, which are tested too. For each divisor, `x86/dividing.py` makes a theorem such as
`known.floor_10 : x86_low64 * n.10 ; div = ...`, which stands in `build/NAME_picked.chyp` and is checked with the rest. The range of the remainder is known, so sums with it often need no
check for overflow (`left_over` in `x86/moves.py`; tested, not proved).
`x % d == 0` needs less than the remainder, and `x86/arithmetic/multiple.chyp` asks in the same way whether its numbers fit.
Its rules are proved in `x86/arithmetic/derived/multiple.chyp`: `machine/derived/multiples.chyp` shows for words of n bits that the multiples of d, and nothing else, go to 0, 1, 2, ...
The rules that are left in `x86/arithmetic/optimize.chyp`, `carry.chyp` and `digits.chyp` are proved in `x86/arithmetic/derived/small.chyp` and `digits.chyp`:
`machine/derived/carries.chyp` says what a carry is in words of n bits, and `machine/derived/digits.chyp` makes a product of two words from four products of half words.
The rules about dividing 32 bits in a register of 64 are proved in `x86/arithmetic/derived/division32.chyp`. `machine/derived/narrow.chyp` has the reason: a quotient and what is left
over are never above the number that is divided, whatever the size, so half a word divided inside a whole word is still half a word. Only the last file says that the halves have 32 bits.

A loop is written with its test at the end, so that each turn takes one jump. `x86/optimize.py` chooses for that where the
loop starts, between the test and the rest, and unfolds the test once before it. That is a rewrite like the others, so the proof covers it.
A branch whose sides only pick a value becomes a choice (`cmov`), or the answer of the test itself (`sete`).

A rule has to be true for every number, also for those that no register holds: with a rule that is only true for
64 bits, such as `x & x = x`, a proof could show 0 = 1. So such a rule asks for the cut to 64 bits, `x86_low64`,
in front, and `words.py` puts that cut there where the value is known to have 64 bits. `byssus check` also tries
numbers above 64 bits, and `tests/test_z3_laws.py` (`pip install z3-solver`) proves most rules about numbers for all inputs.

Chyp's own matcher finds where a rule applies. Add rules to these files in your
directory's `lib/`, or import a file of your own from `lib/x86/optimize.chyp`; `byssus check` runs both sides of each
rule on sample inputs. Rules about particular constants and copies
are too many to list, so `x86/optimize.py` writes those into the proof file. The same goes for loads and stores at particular
addresses, but those are proved: `x86/memory/laws.chyp` has six laws for any address, such as "a store changes nothing at a
place that is apart from it", and `x86/memory.py` works out for each pair of addresses that they are apart.

`byssus asm power.s power` only draws the diagram, which then runs like any other
chyp program. `byssus specialize` works on it with `--no-proof`; its proof search
is too slow for diagrams of assembly, which is what `optimize` is for.

What the proof does not cover: reading `power.s` into a diagram and writing
`power5.s` from one. The reader is tested against a real processor. The writer's
output is read back, rewritten, and compared before it is saved.

Limits:

- Whole-number instructions only: no floating point, and of the vector
  instructions only those in `x86/vector/instructions.chyp`. No jumps to
  computed addresses, no calls out of the file. Arguments come in registers.
- `optimize` writes assembly when no memory is left, and for functions that read or
  store through pointers. A loop over an array works when its length is known. A function
  that takes more than six arguments is refused, because the others are on its caller's stack. Calls must be a loop or the last step: `fact` compiled
  to a real recursive call is refused. It stops with a message in those cases. A program carries only the messages for errors
  that it can give; one that runs programs from memory carries all of them.
- The proofs are equations. They do not say that a loop ends.
- It is assumed that functions return to their caller. Where the processor would
  stop the program (dividing by 0), the diagram gives a number instead.

## What there is of x86-64

The folders in `lib/x86/` are the groups of Intel's manual (Software Developer's Manual, volume 1; the numbers are its sections).
`instructions.chyp` in each has the operation on numbers, `x86_add64`, and the instruction, `x86.addq`, which takes whole registers and gives the flags too. `pick.chyp` and `pick_checked.chyp` say which of them does what,
and the other files have the rules that optimize what this group computes.

| in `lib/x86/` | section | there is | there is not |
|---|---|---|---|
| `registers/` | 3.4.1 | the 16 registers, their lower 32, 16 and 8 bits | `ah`, `bh`, `ch`, `dh` |
| `flags/` | 3.4.3 | what a test of e, ne, l, le, g, ge, b, be, a, ae, s, ns needs; the carry flag as a wire, where `adc`, `sbb` or a test reads it | parity; the overflow flag, as after `jo` |
| `memory/` | 3.3 | loads and stores of 8 to 64 bits, one memory | segments |
| `transfer/` | 5.1.1 | `mov`, `movz`, `movs`, `cmov`, `cltq`, `cqto`, `push`, `pop`, `bswap`, `xchg` | `xadd`, `cmpxchg` |
| `arithmetic/` | 5.1.2 | `add`, `sub`, `inc`, `dec`, `neg`, `cmp`, `imul`, `mul`, `idiv`, `div`, `adc`, `sbb` | `adcx`, `adox`; `mul` and `div` of 8 and 16 bits; `div` of 128-bit numbers |
| `logical/` | 5.1.4 | `and`, `or`, `xor`, `not` | |
| `shift/` | 5.1.5 | `shl`, `shr`, `sar`, `rol`, `ror`, `shld`, `shrd` | `rcl`, `rcr` |
| `bit/` | 5.1.6 | `test`, `set`, `bt`, `bts`, `btr`, `btc`, `bsf`, `bsr`, `popcnt` | `crc32` |
| `bmi/` | 5.1.16 | `andn`, `blsr`, `blsi`, `blsmsk`, `tzcnt`, `lzcnt`; read but not written: `rorx`, `shlx`, `shrx`, `sarx`, `mulx` | `bextr`, `bzhi`, `pdep`, `pext` |
| `control/` | 5.1.7 | `ret`; jumps are the wiring of a diagram | `loop`; jumps to computed addresses, but see "With the program counter in the state" |
| `address/` | 3.7.5, 5.1.13 | base + index * scale + offset, `lea` | |
| `vector/` | 5.6, 5.16 | the whole-number SSE2 and AVX2 instructions that rapidhash needs; for programs made by `compile`, a register as one wire: `whole.chyp` (16 bytes) and `broad.chyp` (32 bytes, only where /proc/cpuinfo says avx2) | the other ones, AVX-512, floating point |
| `io/` | 5.1.9, 5.20 | `in`, `out`, `cli`, `hlt`, for programs made by `compile`, and the devices of a QEMU machine | the other ones; `asm` does not read these |
| `system/linux.chyp`, `control/sysv.chyp` | | how Linux starts a program, `write` and `exit`; how C functions are called | |
| `system/counter.chyp` | | the state with the program counter in it, and the system calls of `linux.chyp` | |
| `system/calls.chyp` | | the system calls that make files in memory and start another program, for `jit` | |
| `system/qemu.chyp` | | how a program starts, reads, writes and ends without an operating system | |

String instructions (5.1.8) are not there at all, and of the system instructions (5.20) only `hlt`.
An instruction that is not there is refused with a message.


## From recursion to loop

    byssus loop power.chyp power --as power_loop

turns a recursion that still has to multiply (or add) after its call into a
loop. The new program carries the pending factor along,
`loop(r, n, x) = r * power(n, x)`, and the rule `regroup_mul` of `loops.chyp`,
`r * (x * y) = (r * x) * y`, does the multiplication first. It is proved that
`power_loop = 1 * power`, which is `power` for a function that gives numbers.

The loop multiplies or adds in another order than the recursion. With numbers of any size the answer is the same. A native program, whose numbers have
64 bits, can stop with "a number does not fit in 64 bits" where a sum on the way is too large, although the answer itself fits.

## Running a whole program

    byssus execute print_power.s --as print_243

runs a whole x86-64 Linux program by rewriting its diagram. `print_power.chyp`
has one definition for each line (`line_20 = movl.1.eax ; line_21`), and each
instruction is a box with 19 wires in and out: the 18 of the processor, and
`out`, what was printed so far. The state is a row of constants in front of a
line. In the theorem of `print_power_run.chyp`, one step is one executed line:

    = (the state) ; line_20 by step_6.line_19
    = (the next state) ; line_21 by step_7.line_20

Each of these steps is a lemma that opens the instruction and works out what it
does. What Linux does is in `x86/system/linux.chyp`. `--as` writes a program that only does
the same system calls, and runs that too. `examples/linux` has both.

It is a small emulator of a Linux process, not of a machine:

- system calls: only `write` (1), which always succeeds, and `exit` (60). There
  is no input, so a program always does the same. (`compile` has `read`, see below.)
- whole-number instructions only, no libc. The registers start at 0, and there
  are no arguments or environment. Addresses are the model's own.
- a call returns to whatever address is on the stack, as on the processor. Jumps
  to a computed address, and code that changes itself, are refused. The first ones work with `--counter`, below.
- about 90 lines each second, plus the check. `byssus run print_power.chyp
  print_power` gives the same answer without a proof, in about a millisecond.
- it stops after 2,000 lines, unless `--limit` says otherwise.

The tests step the same program through a real processor and compare all 16
registers before each instruction.

### With the program counter in the state

    byssus execute jumps.s --counter

Above, a jump is the name of the next line, so there is no program counter, and no way to say where a computed address goes. With
`--counter` the counter is one more part of the state, and the program is data: `jumps_counter.chyp` has a box for each instruction,
and a list with the address of each. `lib/processor.chyp` runs any such list, and knows nothing about x86-64:

| box | |
|---|---|
| `pc.step` | state, code -> next state: finds the instruction at the counter and runs it. It gives the next counter too, and a jump just gives another one |
| `pc.run` | state, code -> answer: steps until the counter is 0 |
| `pc.process` | the step as a process of chapter 7. The code is its input, so other code can come in at any step |

So `jmp *%rax`, `call *table(,%rax,8)` as gcc writes for a `switch`, `ret` to an address that no `call` left, and a program that reads its own
counter all work. It prints what the program prints, but writes no proof of the run.

When the code is known, `byssus specialize` can work the counter out beforehand, here for some `loop.s`:

    byssus specialize loop_counter.chyp pc.go "loop.code ; pc.ready" n.1048576 --as loop_known --no-proof

`pc.go` is `pc.run` written for that (`lib/processor_known.chyp`). For jumps, conditional jumps and loops no address of the code is
left. After `ret` and computed jumps, what is left compares the address with each one in the code.

- Proved: what a step and `pc.run` do for any code (`lib/processor_laws.chyp`), and that for `go_there.s`, an address in `%rbx` and `jmp *%rbx` go
  on at that address, whatever the registers are (`examples/linux/go_there_jump.chyp`).
- Only tested: that the counter and the registers are those of the real processor at each step, that `pc.go` is `pc.run`, and that
  both give the answers of the diagrams that `execute` draws without `--counter`.
- An instruction takes 4 addresses, where real ones take 1 to 15. So a program that depends on their size does something else,
  and code can't be read or written as bytes. The limits of system calls and instructions are those above.

## Native programs

    byssus compile examples/native/power.chyp
    examples/native/build/power 5 3           # prints 243

makes an x86-64 Linux program of a chyp file that has a `main`:

    def main = two.arguments ; power * id ; print

and one that prints a line of text is

    def main = no.arguments ; s.hello_from_chyp * id ; print.text

`examples/native/functions.chyp` has the four shapes of a C function, `void f()`, `int f()`, `int f(int, int)` and `int f(args...)`, each with a main.

As in C, `main` gets argc and argv, and gives the exit status. `lib/process.chyp` says how:
how Linux starts it, and reading arguments, printing and exiting. No assembly is written by hand.
Everything made goes in `build/`, which can be deleted (and what the kernel has checked before, in
`~/.cache/byssus`, which can be deleted too). A loop is made and proved again only if something changed that
its proof depends on: a definition that it reaches, the library, or byssus:

| file | |
|---|---|
| `power.s` | the assembly; every piece says which `def` it comes from |
| `power` | the program |
| `power_loop.chyp`, `_proof.chyp` | a recursion turned into a loop, with its proof (see "From recursion to loop") |
| `power_picked.chyp` | how the instructions were picked, checked by the chyp kernel |

- `lib/native.chyp` says what changes because registers have 64 bits: a program stops with
  an error where a number does not fit. Where the overflow is wanted, `n.64 * add ; wrap` cuts the sum, as `byssus run` does, and doesn't stop. `add.flags` and the
  other boxes of `lib/machine/flags.chyp` say whether there was one, so a program can choose: `n.64 * id * id ; add.flags ; id * ask.over` gives the sum and 1 if it
  overflowed. It also has division, which chyp rounds down, and shifts. A step whose
  result nothing needs is left out, so it doesn't stop the program either: what is printed is right all the same.
  Where the bounds of the numbers show that a result can never fit, the code goes straight to that error and what comes after it is not written; what the
  program prints before it stays. Why such a number never fits is proved for words of any size in `lib/machine/word.chyp`, from the laws of whole numbers. That the
  compiler follows those theorems is tested, not proved.
- When the output can't be written, as on a full disk, the program stops with "the output cannot be written" and its status is 1.
  No box is needed for that. A program that wants to go on uses `app.write`, which gives the trouble as a number.
- An argument that does not fit in 64 bits says so, "an argument does not fit in 64 bits", before the program works out anything with it. A number
  that the program works out says "a number does not fit in 64 bits". The status is 1 for both.
- `lib/heap.chyp` says how pairs and symbols look in memory, how a pair is made, and how it is
  taken apart. `lib/interpreter.chyp` runs programs that are values. See below.
- `lib/x86/pick_checked.chyp` has one rule for each instruction, such as `mul ; fits = sw ; x86.imulq.jo`.
  To use another instruction, add a rule there.
- A recursion that gives a number becomes a loop where byssus can prove that. Otherwise, as in `fib.chyp` and
  `ackermann.chyp`, the program calls itself and keeps on the stack what it still needs.
  The stack has 256 MB. When it is full, the program stops with "the recursion is too deep".
- `x86/native.py` takes programs, and pairs whose form is known, apart while compiling. It cuts
  the program into pieces, and chooses registers and what goes on the stack. It does not know what an instruction computes, only
  how `idivq`, `syscall`, `pushq`, `popq` and calls use registers and the stack.

What is proved: the loop, and each piece's rewriting with the rules of `x86/pick_checked.chyp`. What is
only tested: those rules (also at the edges of 64 bits), and everything that `x86/native.py` does, which is checked for each program as told below.

`compile` also reads its assembly back, as CompCert checks some of its steps after the fact (`x86/readback.py`). It follows every way through each function,
from one label to the next, and compares what is in the registers, on the stack, in memory and in the output with the diagram of the instructions.
It looks at overflow checks, at the room left on the stack, and that a pair is not used after it was dropped. If something differs, there is no program.
It says how many functions it read, and names the others with the reason. Not covered: the data in the file, and whether a write or a stop comes first where the diagram does not say it (those functions are named). The reader
is on trust itself, with the meaning of the instructions in `lib/x86/`.

Whether the diagrams do what the source says is a check of its own (`x86/meaning.py`), as `x86/native.py` decides a lot. For each piece it runs the diagram
and the chyp source on the same unknown inputs, and opens definitions of the source until both give the same, or go on with the same program and the same
input. At a test it looks at both sides. If they differ, there is no program. Together with the reading above: if the program gives an answer, the source gives
that answer, as far as the pieces were compared. It says how many were, and names the others with the reason: those that work on arrays, the JIT, a few that are
too long, and some that shift or cut numbers: such sums can be written in many ways, so there it refuses only if it finds inputs for which the piece is wrong.
Not covered: programs that never end, and source that is left out although it might never end or stop. On trust: the check itself, what `heap.chyp` says about
how values are kept in memory, `native_add` and the like, and the interpreter for programs that are only known while running. This is a check of each
program that is compiled, not a proof about the compiler, and chyp's kernel has no part in it.
`tests/test_native.py` compares programs, random ones too, with the Python runtime.

A product or a sum that is still pending can get too big in a loop although the final answer would
fit, as in 0 times something large, or a large number and its opposite. Then the program stops too: it gives an error, not a wrong answer.

**Checks.** `must.equal` gives a value if its two inputs are the same, and stops the program if not. For numbers it is one comparison
and one jump. After it, both inputs and the answer are one value, so whatever else uses an input can take the answer, and a second check
of the same two values is dropped: `square.chyp` checks twice and its assembly once. The rules `pick_same_...` in `lib/x86/pick_checked.chyp` do this.
They are the Frobenius rules of `copy` and `must.equal`. They work inside one piece, not across a test or a loop, and never move a check
to before something that the program writes.

**Lists and other pairs.** A pair whose form is only known when the program runs, such as a list,
takes 32 bytes: for both parts a kind (0 number, 1 pair, 2 symbol, 3 name of a definition) and a
number or address.
`reverse.chyp` is an example, and `print.value` prints any value. There are 1 GB for pairs, which
is 33,554,432 of them at the same time. When more are needed, the program stops with "there is no memory
left for more pairs". These addresses are taken at the start: with a limit on them below about 1.3 GB (`ulimit -v`), Linux ends such a
program with a segmentation fault before its first instruction. Linux gives the memory when it is first used, so a machine that has less
than that free may end the program without this message.

**When a pair ends.** The memory of a pair is used again when nothing leads to the pair any more. There is no garbage collector: the
diagram shows where a wire ends. `lists.chyp` makes, turns round and adds up lists for as long as you want, in the memory of one list.

- Each pair has a count of the wires and pairs that lead to it. `lib/heap.chyp` says how: `heap.keep` adds one, `heap.drop` takes one away,
  and at 0 the pair is the first that `heap.pair` takes again. Pairs can't lead to themselves, so none is forgotten.
- `native.py` finds where a pair is used last, after the instructions of a piece have their order. Most wires need no counting: a pair
  that is handed on once keeps its count. Where a pair ends and its parts go on, as in a walk through a list, `heap.open`
  takes the parts out, and the next pair is written in the same place.
- A dropped pair keeps its parts until its place is used again. So dropping a long list takes no longer than dropping one pair,
  but the count of its parts is late by that much.
- What `jit` gets, and pairs that are written in the file, stay for ever.
- This is tested, not proved: `tests/test_memory.py` runs random programs 3,000 times over with room for 1,000 pairs, and
  spoils pairs that are given back.

**Programs as values.** `quote.f` is a pair with a tag and the name of `f`, as in the Python runtime, and
the name leads to the address of the code of `f`. A program that is only known while the compiled program runs
goes to `heap.run`, an interpreter in `lib/interpreter.chyp`, which is itself compiled from Chyp.
It runs every kind of program that the Python runtime does, also those that the supercompiler makes. So a program
can make another one while it runs: `special.chyp` has the supercompiler of `lib/supercompiler.chyp` in it as native code.

    byssus compile examples/native/special.chyp
    examples/native/build/special 5 3         # makes a power program for n = 5, prints it, and runs it on 3

- The code of `f` takes and gives any value, but not the world, so a program in memory can't print by itself. It can ask for it, see below.
- The operations `peek`, `poke` and `checked` in a program from memory stop with an error.
  So does `body`, unless the compiled program itself uses `body` (then all programs it may ask for are written in the file).
- The first time, compiling `special.chyp` takes about three minutes, most of it for the chyp kernel to check
  how the instructions were picked. Later it takes about 20 seconds. With `jit`, as in `sums.chyp`, the first time takes
  three to four minutes, because the compiler also compiles all of `lib/jit.chyp`.

**A program and the world as two processes.** With `import lib.interact` a program does not carry the world. It is a process of
`lib/stateful.chyp`: each step takes an answer and gives a request, such as `(print . 7)`, `(ask . word)`, `(read . 0)`, `(line . 0)`,
`(text . characters)` or `(exit . 0)`. The world is the other process, `(world . request) -> (next world . answer)`, made of the boxes of `process.chyp`:

    def main = no.arguments ; my.program * id ; interact

So a program that was made or picked while the native program runs can read and print too. The same file runs on Linux and in QEMU.
`lib/interact_laws.chyp` proves that a request does what its box does (`to.print` is `print.value`), and that one round is a step of the program and then one of
the world. Whole conversations are only tested. Such a program is run by the interpreter; one that passes the world by hand is compiled, and faster.

**Machine code for a program that was made while running.** The box `jit` of `lib/jit.chyp` takes a program and
gives one that does the same and is faster. It writes assembly, has `as` and `ld` make machine code of it, and `run` jumps there:

    def special = quote.power * id ; smix ; jit

`sums.chyp` uses it to add 1^n + 2^n + ... + count^n. One million runs of the program for n = 2 took 0.008
seconds here, and 0.6 seconds with the interpreter.

- `lib/jit.chyp` is plain Chyp. It picks instructions and registers, and writes them as text. While the code is made it is
  a list of lines, so this also runs in the Python runtime. There `jit` gives the program itself.
- The native program starts `/usr/bin/as` and `/usr/bin/ld` with the system calls in `lib/x86/system/calls.chyp`. The files between
  them are only in memory. The machine that runs the program needs both; without them the interpreter runs what `jit` gets.
- That takes about 4 milliseconds for each program. For `sums.chyp` with n = 2 it is worth it from about 5,000 runs of the program on.
- In QEMU there is no `as` and no `ld`, so `jit` does nothing there: `qemu.jit` in `lib/x86/system/qemu.chyp`.
- Machine code is made for programs of whole numbers with `add`, `sub`, `mul`, `eq`, `lt`, `band`, `bor`, `bxor`,
  tests that pick one of two programs, and `div` and `mod` by a known number from 2 up. Calls are written out in place.
- `jit` gives any other program back as it was, and the interpreter runs it: programs with pairs or symbols, programs that
  still call themselves (loops), and those that need more than 12 registers or 1000 lines. An input that is
  not a number also goes to the interpreter.
- The variables of a program must all have different numbers, as the supercompiler makes them.
- There are 16 MB for machine code, never freed. When they are full, `jit` gives programs back as they were. This memory can
  be written and run at the same time. Only programs that use `jit` have it, and some hardened systems may refuse to start them.
- None of the generated code is proved. The kernel checks how the instructions of `jit` itself were picked, not that the
  assembly it writes means the program. `tests/test_jit.py` runs random programs.

**Arrays.** See the next section.

Not supported: `write` is assumed to write everything. The names in `lib/process.chyp`, such as `print` and `number`, and those
that start with `heap.` or `jit.` are taken.

### Several processors

Boxes that stand side by side have no wire between them, so a diagram doesn't say which of them runs first. `compile` uses that for one kind of
program: `main` calls a program that calls itself several times side by side and puts the answers together, as `fib` in `examples/native` does.
The calls a few steps down become up to 256 parts, and the processors take one after another. Nothing is regrouped, so any program may put the answers
together: a `-`, a pair, or one that merges two sorted lists.

- An answer may be anything: a number, a pair, a list, a tree, a program. Each thread is a process with memory of its own, so a pair that it gives
  away is copied to memory that all of them see (`lib/answers.chyp`). There is room for 640 MB of such pairs. What finds no room is worked out again.
- The other processors start only after 0.3 ms of work. A short job takes about 0.1 to 0.2 ms longer than without sharing.
- How many: as many as the process may use when it runs (`taskset`, or the limit of a container). `byssus compile FILE --threads N` sets the
  number, and `--threads 1` turns sharing off. The compiled bytes don't depend on the machine that compiles.
- Time next to one thread, on 4 processors (medians of 9 runs): 55% with 2 threads and 30% with 4 for a tree whose ends take work, 71% and 57% for a
  sorted list, 88% and 82% for a tree whose ends take none. 8 or 16 threads
  on 4 processors take the same as 4, up to 3% apart.
- A program that starts processes itself is left alone, and so is one that needs a recursive program to find what a call gets, such as one half of a
  list: every part would go through the list again. Only the first such call in `main` is shared.

Proved in Chyp, for every program of this form and any answers: the steps above the parts, reading a table of answers, give what the plain program gives.
The table may have the parts in any order, some twice or not at all, as when a thread is killed. The proof has finite tables in place of the test and
the other programs, because a rule about programs is only true for those that end; a run that ends asks finitely many questions, so tables cover it. It is in `sharing/` of
byssus-proofs, beside each release.
Not proved, only tested: that the program which `compile` writes does what the proved one says, and the copying of pairs. On trust: that Linux gives
each part to one thread and shows all of them the same memory.

## Files in Python, and functions for C

The commands take a file in Python too, and translate it to Chyp first. With `fifth.py`:

    def fifth(x):
        y = x * x
        return y * y * x

    byssus run fifth.py fifth 3              # 243; inputs and answers are as in Python: 5, "(2, 3)"
    byssus compile fifth.py                  # build/fifth.s and build/fifth.o
    byssus specialize power.py power 5 --as power5

Whole numbers, pairs, `if`, `while`, `for ... in range(...)`, `break`, `return` and `print` are translated. Anything else is refused, with its line and the
reason: [`examples/from-python`](../examples/from-python/README.md) has the list. That a translation does what Python does is tested, not proved.
Dividing by 0 stops the program, and so do sums and `<` with a pair.
`run`, `check` and `draw` leave nothing in your folder. `compile` and `specialize` write the Chyp beside the file, `fifth.chyp`, and never over a file that byssus didn't make.

A file with a `main`, or with code that prints, becomes a program. Without one, `compile` makes a function that C can call, also from a `.chyp` file. If more than
one function could be meant, name it: `byssus compile FILE NAME`. This is all of `fifth`, without comments:

    fifth:
        movq    %rdi, %rax
        imulq   %rdi, %rax
        jo      .Lfifth.too.big
        imulq   %rax, %rax
        jo      .Lfifth.too.big
        imulq   %rdi, %rax
        jo      .Lfifth.too.big
        movq    $0, %rdx
        ret
    .Lfifth.too.big:
        movq    $3, %rdx
        ret

- It takes up to 6 whole numbers of 64 bits and gives one. Inside, it may use pairs.
- Numbers in Chyp have no limit, so a function says when one does not fit in 64 bits. In C it is `struct { long value, trouble; } fifth(long);`, where
  `trouble` is 0 if there is a value. A function that can't stop is a plain `long f(long)`. The first lines of the `.s` file say which one it is.
- `gcc main.c build/fifth.o` puts both together. A recursion that can't be made a loop has a stack of its own: only one thread at a time can call
  such a function, and it needs `gcc -no-pie`. The `.s` file says so.
- As for programs, how its instructions were picked is proved, the assembly is read back and compared with the diagrams, and the rest is tested.

## Running a directory, and releases

`byssus run DIRECTORY ARGUMENT...` looks for the file with a `def main` (with more than one: the one named `main.chyp` or as the directory).
It copies that file, and those that it imports, to `~/.cache/byssus/programs`, adds what they use of the library, compiles there, and starts the
program with the arguments, which has the terminal and gives its own exit status. Your directory is not touched. The next time, the
program is there already, until a file or byssus changes. A `lib/` of your own is used where there is one.
This needs Linux on x86-64, with `as` and `ld` (binutils). `byssus compile DIRECTORY` makes the program in `build/` in place.

`--release`, for `run` and `compile`, uses the strongest supercompiler before compiling, the one of `specialize --whole`. In your files it looks for
calls whose first inputs are written in the program, such as an interpreter with the program that it runs, and specializes each to them. What it made
is in `build/`, in Chyp. A small interpreter with the factorial in it goes from 1606 instructions to 292 (`tests/test_release.py`).

- Calls that reach memory, files or C libraries stay as they are, because there the supercompiler can't know what the machine will answer. So a program
  that works in memory all the time gains nothing: for a file searcher written that way, the release is the same program, byte for byte.
- Each call has 10 seconds, and what is made may have at most twice the boxes of what it replaces (up to 200 are always fine). If that fails, it is tried
  again as `specialize` does it without `--whole`. If that fails too, the call stays, and `compile` says why.
- **Tested, not proved**: each new program is compared with the old one on up to 200 sample inputs, and is not used if one answer differs.

## Without an operating system

    byssus compile examples/native/power.chyp --for qemu
    byssus boot examples/native/build/power.efi 5 3      # prints 243

makes a program of the same file that runs on a machine with nothing else on it. QEMU makes that machine, and its
UEFI firmware, which starts in 64-bit mode, loads the program and jumps to it. The program never calls the firmware.
No assembly is written by hand here either. Next to the `.efi` file, `build/` gets `power_qemu.s` and `power_qemu_picked.chyp`.

A program talks to the system through one layer, `lib/system.chyp`: `enter`, `write`, `read`, `exit` and `room`.

| | Linux | QEMU, in `lib/x86/system/qemu.chyp` |
|---|---|---|
| `enter` | argc and argv are on the stack | reads the words behind `-append` from a port, and puts argc and argv in memory |
| `write` | system call 1 | sends byte after byte to a serial port: the first for file 1, the second for file 2 |
| `read` | system call 0, one byte | asks the serial ports and the keyboard, again and again, until one of them has a byte |
| `exit` | system call 60 | gives QEMU the status through a port, or switches the machine off |
| memory | `.bss`, from Linux | `.bss`, from the firmware when it loads the program |

`read` puts the next byte in memory and gives 1, or 0 at the end. `process.chyp` has `read.line` and `read.number` on top of it:

    printf '1\n41' | examples/native/build/sum                  # prints 42
    printf '1\n41' | byssus boot examples/native/build/sum.efi  # prints 42
    byssus boot --window examples/native/build/sum.efi          # the keys pressed in the window go to the program

In the machine a key is only a number, such as 30 for A. `qemu.chyp` has the table of a US keyboard, with Shift, Backspace and
Ctrl-D for the end, and shows what is typed on the first serial port, so it is in the terminal and not in the window.

For another system, write a file such as `lib/x86/system/qemu.chyp`: a def `qemu.write` there takes the place of `write`. Python has to
know which register holds something at the start (`STARTS` in `x86/program.py`), and how to make the file (`assemble` in `x86/build.py`).

- `lib/x86/io/instructions.chyp` has the instructions `in`, `out`, `cli` and `hlt`, and says what we assume about the devices. It is only
  tested, not proved, that `qemu.chyp` does the same as `system.chyp` (`tests/test_system.py`). As for Linux, the kernel
  checks how the instructions were picked.
- `boot` needs `qemu-system-x86_64` and the OVMF firmware. It leaves out the codes with which the firmware clears the screen.
- `boot` sends what it reads to the third serial port, and then the character 4 (Ctrl-D), which is the end there. So a file with
  that character in it ends early. The program waits for a byte by asking all the time, which keeps the processor busy.
- `read.line` gives at most 4095 characters at a time; the rest of a longer line comes next.
- The words can have 4094 characters together. The status that `boot` gives is right up to 127.
- The machine is QEMU's `q35`. Another machine may have its ports elsewhere. The same file also starts from a disk, as
  `EFI/BOOT/BOOTX64.EFI`, but then it has no arguments.

## Arrays as values

    import lib.array_native

    def a = array.add ; array.stored
    def main = two.arrays ; a * id ; print.array

    byssus compile examples/native/add.chyp
    examples/native/build/add 1 2 3 10 20 30  # prints (11 22 33)

An array of whole numbers goes along one wire, as a number does. It has no address, and nothing can change it.
`array.add` is `b + c` for whole arrays, and says nothing about an order. This is Fortran's view, with one difference: Fortran's
programmer has to promise that two arrays do not overlap, and here they cannot.

| box | |
|---|---|
| `array.make` | how many, program -> the array of program(0), program(1), ... |
| `array.size`, `array.at` | the size; the number at a place, or 0 where there is none. The first place is 0 |
| `array.add`, `array.sub`, `array.mul`, `array.times` | b + c, b - c, b * c number by number, and a number times b |
| `array.map`, `array.zip` | any program on every number of one array, or on those of two |
| `array.put` | a new array with one other number. The old one is still there |
| `array.sum`, `array.fold` | all numbers together |
| `array.scan` | a program on b(0) and b(1), then on that and b(2), and so on, from left to right. With + these are the running totals |
| `array.highs`, `array.lows` | the highest number so far at each place, or the lowest |
| `array.highest`, `array.lowest` | the highest or lowest number of all. 0 for the empty array |
| `array.reverse` | from the last number to the first |
| `array.take`, `array.drop` | the first numbers, or all others. Below 0 they count from the end. `take` adds 0s if there are not enough |
| `array.take.or` | the same with a number of your own in place of 0: that number, how many, b. Take 0 before a sum, 1 before a product |
| `array.outer` | a program on every number of b with every number of c, one row after the other |
| `array.fold.rows` | program, start, sizes, b -> `array.fold` of each row, where b is cut in rows of these sizes, one after the other. A row ends where b ends |
| `array.matmul` | k, p, q, b, c -> k products of matrices: b has p columns, c has p rows and q columns |
| `array.matmul.three` | k, p, q, s, b, c, d -> b times c times d, in the order that takes fewer multiplications |
| `array.stored` | the same array; a native program works out its numbers here. It also makes an array of a list |

`lib/array.chyp` defines all of them in Chyp, on lists: `(11 22 33)` is an array, and 0 is the empty one. Two arrays of different sizes
do not fit together, and give the empty array. What is not a number counts as 0.

`lib/array_laws.chyp` has the laws. Three things are proved from them: reading b after changing a gives the old b, also
if both were the same array, and what one number of b + c is. The laws themselves, such as b + c = c + b, are not proved but run on many arrays.

`scan`, `reverse`, `take`, `drop` and `outer` come from APL. Examples: `average.chyp`, `totals.chyp`, `table.chyp` and `water.chyp` in `examples/native`.
Four things are proved about them: `reverse` keeps the size, which number it has at each place, reversing twice gives b(i) again,
and `outer` has rows times columns numbers. The other laws, such as that the sum of `take` and of `drop` is the sum of b, are run on many arrays.
The laws of `highs`, `lows`, `highest` and `lowest` are cases of theorems for any operation and any order (`theorems/algebra/folds`, `theorems/order/choice`).
In a native program the sum of the sums of rows is one loop over all numbers, however long each row is. Why that is the same is a theorem for any
operation with a unit (`rows_flat` in `theorems/arrays/loops`). If a number does not fit on the way, the rows are added one by one. Example: `weeks.chyp`.
The one difference with APL is `scan` with a program such as `sub`, where the order matters: APL works out each number from the right.

A matrix is its rows, one after the other, and k matrices are one after the other too. If the sizes do not fit, or one is 0, the product is the empty array.
(b * c) * d and b * (c * d) are the same, but one can take far more multiplications. So where a program multiplies a product, `byssus compile`
replaces that with `array.matmul.from.left` or `.from.right`, by a rule of `lib/array_laws.chyp`. It writes the step to `build/NAME_grouped.chyp`, and the kernel checks it.
What these boxes do is in `lib/array.chyp`: they compare the two numbers of multiplications. If the sizes are known while compiling, only the better way is in the program;
otherwise it chooses when it runs. This is for three matrices in one definition; of a longer product only two steps are grouped. The laws are not proved, but run on many
arrays. One order can stop because a number in between does not fit in 64 bits, where the other does not.

A native program does not make lists, unless something takes the array apart as a list. `lib/array_native.chyp` says how:

- While compiling, an array is its size and the program for one number. So `3 * b + c` in `axpy.chyp` becomes one loop, without an
  array in between.
- `array.stored`, or a program that copies the array, puts the numbers in memory next to each other, in the 1 GB that pairs use too:
  134,217,724 numbers at most.
- When nothing needs an array any more, its memory is used for a later one of about the same size. A wire is used once and `copy` says where
  that is not so, so the compiler knows where to count: `heap.array.keep` where one more place gets an array, `heap.array.drop` after its last use.
- `a + b` is written over a, or over b, if nothing else needs that one. No program can see the difference.
- `reverse`, `take` and `drop` only say where to read, so they make no loop of their own. What `take` gives is read in one loop,
  with 0s before and after it in others. `array.scan` is one loop, written over b if nothing else needs it, and `array.outer` is one loop in
  another. `array.matmul` is four, and divides nothing.
- `array.scan` or `array.outer`, and then `array.sum` or `array.fold` in the same definition, is one pass that writes nothing to memory.
- A loop has its test at the end, and does not ask if its counter still fits in 64 bits after it was found to be less than the end. These
  changes to loops are laws in `lib/category/numbers/` and `traced/turned.chyp`; that the compiler uses them where they hold is tested, not proved.
- `array.put` writes one number in the same memory, if nothing else needs the old array. Otherwise it copies the array first. So
  `sieve.chyp`, which finds primes with one change after the other, takes one store for each, for an array of any size.
- An array of up to 4 numbers, whose size is known while compiling, is not in memory at all: its numbers are in registers.
- `array.add` and the others do not check each place, since their loops only go over places that exist. `array.at` does check.

`x86/native.py` knows the names of a few boxes (`array.sized`, `array.size`, `array.at`, `array.stored`, `array.scan`, `array.outer`, `array.matmul`, `array.fold`) and `array.in`, and that a program for one number may
wait until a number is needed. It also places `heap.array.keep` and `heap.array.drop`. That it does this right is tested against the Python runtime, not proved. There are no vector instructions yet, only whole
numbers, and one dimension. In the Python runtime, `array.at` walks along the list, so large arrays are slow there.

## Apps: strings, files and other programs

A program written only in chyp can be a normal command line tool. `examples/native/todo.chyp` is one, about 100 lines long: a list of things
to do in a file.

    byssus compile examples/native/todo.chyp
    examples/native/build/todo buy some bread
    examples/native/build/todo                # prints 1. buy some bread

`import lib.app` brings all of this:

| file | |
|---|---|
| `lib/list.chyp` | lists of anything: `list.join`, `turn`, `size`, `at`, `take`, `skip`, `map`, `keep`, `fold`, `each`, `sort` |
| `lib/list_laws.chyp` | laws of these boxes for all lists: mapping, filtering and folding a joined list, two maps as one, turning round, lengths, and `list.back`, the fold from the last item. They follow from one induction, which is assumed and tested |
| `lib/string_laws.chyp` | the same for strings: what a joined string starts and ends with, upper and lower case |
| `lib/string.chyp` | a string is the list of its characters: `string.split`, `merge`, `find`, `replace`, `lines`, `words`, `trim`, `upper`, `number`, `show`, ... |
| `lib/app.chyp` | with strings: `app.arguments`, `print`, `input`, `read`, `save`, `append`, `list`, `kind`, `folder`, `variable`, and `app.start`, which runs an installed program and gives what it printed |
| `lib/io.chyp` | for a first program: the two ends of C's `main` (`no.arguments`, `first.argument`, `exit.zero`, `exit.status`, `exit.trouble`), and `put.text`, `put.line`, `put.number`, `put.value`, `get.line`, `get.lines`, `ask.line`. `examples/native/greet.chyp` uses it |
| `lib/file.chyp` | the same with addresses, without copying: `file.map` has a file of any size in memory at once |
| `lib/net.chyp` | connections over TCP: `net.connect`, `serve`, `accept`, `receive`. `app.write` and `app.fetch` work on them. `examples/native/serve.chyp` is a small web server |
| `lib/interact_app.chyp` | files, folders and other programs as requests, for a program that never has the world (see `interact.chyp`) |

- A text is written as a symbol: `s.nothing_to_do ; string.text` is "nothing to do". `n.47 ; string.one` is "/".
- `each` runs a program for every item, with the world: `quote.show * id * id ; list.each`.
- Where something can go wrong there is a trouble: 0, or minus the error number of Linux, such as -2 for no such file.
- The system calls are in `lib/x86/system/calls.chyp`. To use another one, add its def there, and its number in `x86/pieces.py`.
- `byssus run` never touches files: there every system call answers -1. `compile --for qemu` refuses them.
- A string takes 32 bytes for each character, so `app.read` is for files up to about 30 MB. For more, `file.map`.
- `net.chyp` has TCP over IPv4, not encrypted; for https, run `curl` with `app.start`. `net.serve` is only for this computer, `net.public` for all.
- Which program runs has to be known while compiling, if it gets the world. So choose with `ite` and a def for each case, as `todo.chyp`
  does, not with a table of programs. A process of `interact_app.chyp` can come out of a table.
- **Tested, not proved**: strings against Python's own on random inputs, in the runtime and as a native program (`tests/test_strings.py`),
  and files and other programs on Linux (`tests/test_app.py`, `test_net.py`, `test_clib.py`). `net.public` was not run, and neither were `app.remove`, `file.remove` and `folder.remove`.
- Not there yet: numbers with decimals, a program that runs while this one goes on.

### Functions of C libraries

    def clib.z.crc32 = del * del * del * n.m1 * id          # so far, address, how many bytes, memory -> the new one, memory

A box `clib.LIBRARY.FUNCTION` is a function of an installed library, here `crc32` of `libz.so`. It takes whole numbers and addresses,
at most 6, and the memory last, and gives a number and the memory. The def is what the Python runtime gives, which has no C libraries.
`examples/native/query.chyp` is a small `sqlite3` made this way. `ld` joins the library, and needs no headers.

- **What a library does is assumed.** Chyp can't look inside, and a wrong address there can break anything.
- A proof can open such a def, also one of `lib/x86/system/calls.chyp`, and then it is about a machine without Linux and without the library: "making a folder
  never works" holds there. `check` names these defs after `assumes:`.
- A C `int` fills half of the register, so take the lower half with its sign: `n.32 * id ; wrap`, one instruction. For an `unsigned` it is `id * n.4294967295 ; band`.
- C only writes what `printf` and `puts` keep when it is told to, with `clib.c.fflush` of 0.
- Not there: numbers with decimals, functions that call back into the program, and QEMU.

## Unification

`lib/unify.chyp` finds values for the variables that make two terms equal, if there are any. Type inference, Prolog and resolution need it.

    byssus run examples/basics/unify_terms.chyp answer       # f(X, g(Y)) = f(g(Z), X) gives X := g(Z), Y := Z

Every value is a term: numbers below 0 are variables, other numbers and symbols are constants, and pairs are what is built from them. So a
clause of Prolog is a term too. `unify` takes two terms and gives a substitution, a list of (variable . term), or `s.no`.
`unify.with` goes on from a substitution, `unify.all` takes a list of equations, `term.apply` fills in, and `term.fresh` gives new variables.

- **Proved**, for all terms (`lib/unify_laws.chyp` has the theorems, as rules to use in other proofs): with m = `unify(a, b)`, m(a) = m(b);
  whatever else makes a and b equal goes through m, in only one way, so m is the most general answer (a coequalizer); if the
  answer is `s.no`, nothing makes them equal. The proofs have 5,210 steps, 3.4 MB of text. They are in `byssus-proofs`, beside each release.
- What they take on trust, 194 rules: about three quarters say that running the text of a program does what the program does, and that texts and values can be copied and discarded. The others are about
  choices, equality, pairs and whole numbers, that each program which calls itself ends, that calling one of the named programs is running it, and two rules for induction.
- **Only tested**: `unify.all`, on 4,000 random problems against a second algorithm and on exercises of a course, and `term.fresh`, on 300 random terms.
- It is Robinson's algorithm of 1965, which writes values out in full, so some small problems have an answer that is exponentially large.

## The native program: a live shell, `run` and `specialize`

`examples/shell` is written in Chyp, and compiles to one x86-64 program for Linux, `byssus`. It has a shell for Chyp, and runs and specializes definitions, without
Python. For every other command, such as `byssus check`, it starts the part that is written in Python with `python3 -m byssus`, so that has to be installed.
`BYSSUS_PYTHON` may name another Python.

    cd examples/shell
    byssus compile byssus.chyp      # about nine minutes on four processors, and five once its proofs are checked
    build/byssus my.chyp

    ⌁ n.4 ; fact
    n.24
    ⌁ :w n.7 * n.2 ; sw ; sub
    ╷     n.7
    │ ╷   n.2
    2─1   n.2 * n.7 ; sub = n.m5
    ╵     n.m5
    ⌁ def twice = copy ; add
    twice : 1 -> 1

- Type a diagram, and its answer is written as a diagram too. A diagram with inputs gives its type, such as `2 -> 1`, and its drawing.
  After an answer that is a string comes its text: `n.72 * (n.105 * n.0 ; cons) ; cons # Hi`.
- `:w DIAGRAM` draws it with the values on its wires, one box in each row. The digits say in which order a box takes its wires, when they are
  crossed.
- `def`, `let`, `gen`, `rule` and `import` are remembered until the end. Constants and basic boxes need no `gen` in the shell.
- When `my.chyp`, or a file that it imports, is saved, byssus reads it again, says what is wrong in it, adds what was typed,
  and gives the last answer again. So an editor beside it shows the result of every change.
- `:names START` lists boxes with their types, and the Tab key writes the rest of a name. `:check` starts `byssus check` for the proofs, if the part in Python is installed.
- Ctrl-C ends a program that runs too long, but not the shell. Each answer is worked out in a process of its own.

For scripts and agents, `byssus FILE -c DIAGRAM` gives one answer, and lines can come from a pipe. Answers go to the output, mistakes to
the errors, and the status is 0 if the last line went well. `byssus run FILE.chyp NAME INPUT...` gives what one definition gives, and writes the
same as the part in Python does. But numbers have 64 bits: when one doesn't fit, it says so and stops, where Python goes on.

`byssus specialize FILE.chyp NAME INPUT... --as NEW`, also with `--runs` or `--whole`, writes the same `NEW.chyp` and `NEW_proof.chyp` as the part in Python does. It
runs the supercompiler of the library (`lib/supercompiler.chyp`) and the proof finder (`lib/compiler/proving.chyp`), which are inside, as any other Chyp program. Large
results take longer than in Python. The part in Python checks the proof, if it is there. If it
isn't, the native program checks it itself (`lib/compiler/reading.chyp` and `checking.chyp`), and `byssus check FILE.chyp` does the same for any one file with proofs. It
follows every step, looks that each definition of the new program has its theorem, runs the rules that the file only states, and refuses a rule that erases something that is not
known to end. It takes the proofs of byssus's own library as they are. It refuses a few ways of writing a proof that Chyp takes, and rules that hold only for programs that end, such as
`run_ite`: for those use the part in Python, which looks at each step. It tries a rule on fewer inputs, but also on the numbers that the rule and its definitions name. As the
part in Python, it names the rules that a proof rests on and that were only tried. This check is tested against Chyp's, not proved.
With `--no-check` nobody checks the proof.

There is one interpreter: `lib/interpreter.chyp`, which native programs also have inside for programs that they make while they run. The shell turns every
definition that it reads into a program for it, see `machine.chyp`. The boxes `wrap`, `shl`, `shr`, `peek`, `poke` and
`checked` are definitions there and in `memory.chyp`. So the memory of a program is a list here, as in Python, and not the memory of the process.

The program needs Linux on x86-64, and nothing else: no libraries, and no instruction that a processor of that kind may lack. It reserves 1.3 GB of
addresses, but uses memory only as answers need it. `python examples/shell/release.py FOLDER` makes the file for a release, and
`--check FILE` builds it again and says whether a file is the same, byte for byte.

The program made that way carries the whole prelude: a file with `import lib.app` works in an empty folder. A `lib/` next to the file goes first. Compiled
by hand, as above, it carries nothing, unless you write the prelude into the source before: `python prelude.py .`. The prelude is read while the program is
compiled, by the same Chyp that reads files later, and what it finds is written in the program. So an import takes the finished table, without reading any text.
Only `import ... as`, an import after other statements, and a `lib/` where a file that is needed says something else than the one inside
(comments and proofs apart) are read as text. For `:check`, the proofs still need `lib/`.

What it does not do: it does not check proofs itself, numbers have 64 bits, types are numbers or names with `*` between, and there are no boxes for files,
which `byssus run` doesn't have either. A sum that is cut to 64 bits with `wrap` has to fit in 64 bits before. It is tested against `byssus run`, and
nothing about it is proved.

## How it follows Programs as Diagrams

The prelude (`run.chyp`) is Pavlovic's monoidal computer: one wire type for data
and programs, `copy` and `del`, the evaluator `run` and the partial evaluator
`pev`, with `[p y] d = p (y, d)` as the law `run_pev`.

`supercompiler.chyp` defines `smix : 2 -> 1`, which meets the same equation as
`pev` but drives the program with what is known instead of wrapping it. It is
written in chyp, so it can be applied to itself. `examples/interpreter` does all
three Futamura projections for a small language with recursion:

| | |
|---|---|
| `smix(interp, source)` | the source program compiled, with no interpreter left in it |
| `smix(mix, interp)` | a compiler; it gives the same output as the line above |
| `smix(mix, mix)` | a compiler generator; given `interp` it gives the same compiler, and given `mix` it gives itself |

A call below an unknown test is compared with the calls that led to it, after Turchin's supercompiler. If it is an earlier one
that has grown, only what both have in common stays known, and everything is done again from the start with that. This cannot make
the result wrong: a configuration is a diagram, an instance of a general shape is that shape after another diagram, and composition is
associative (`lib/turchin_laws.chyp`). When to do it is a choice, and is tested. `mix` is made of `smix.plain` in `lib/mix.chyp`, which does not
compare calls, because that makes a much smaller supercompiler to specialize.

There is one driver, after Turchin, with a setting. In `smix` it follows each call alone, so that the proofs can follow. `smix.whole`, or
`byssus specialize --whole`, is the same without that setting. It follows a call together with what waits for its
result, and each branch of a test knows what the test has shown. After `n mod 2` it knows whether n is odd, also for `n + 1` and `n - 1`, so a function has a
version for odd n and one for even n where that saves a test. `specialize match.chyp match` with a known pattern then gives
Knuth, Morris and Pratt's search, without repeated questions: at most two comparisons for each item of the text, however long the pattern. Its results are tested,
not proved, and can have many more definitions; after 150 of them, calls are followed alone.

It works from the outside in: a call whose result goes into a pair, or on to another program, is put off until something asks for it.
So a program that builds a list and one that reads it come out as one that never builds it, and what nobody asks for is not worked out.

Checked against arXiv 2208.03817v4: `run` and `pev` are its sections 2.2.1 and
2.2.2, and the table is section 6.2.2, "Supercompilation", where the book's
specializer S is `mix`, C1 is `smix(interp, -)`, C2 is `smix(mix, interp)` and C3
is `smix(mix, mix)`. The book lets the source and target languages differ. Here
the target is always the chyp language itself.

`lib/computer_laws.chyp` has the book's equations about programs. From `smix * id ; run = pev * id ; run`, which says what a
supercompiler is and is only tested, it proves the three projections. It also proves that composing programs can be grouped in any
way (2.2.3). `lib/pure/fixpoint.chyp` proves the Fundamental Theorem (3.3): `fixpoint(p)` is a program that runs `p` on itself and the input.

`lib/stateful.chyp` has chapter 7, "Stateful computing", as boxes. A process is a program `(state . input) -> (next state . output)`:

| box | section | |
|---|---|---|
| `state.run`, `state.next`, `state.out` | 7.1, 7.3 | one step of a program: its next version, and the output |
| `state.pair` | 7.1 | a process from its two halves |
| `state.simulated` | 7.2 | does one process imitate another, for this state and input? |
| `state.program` | 7.4 | process, state -> a program that has the state inside |
| `state.fixed` | 7.4 | a function as a process whose state never changes |
| `state.imperative`, `state.run.padded` | 7.5 | the same with the state in front, so that it can be read back |
| `state.process` | 7.5 | from such programs back to the process |
| `state.trace`, `state.all`, `state.watch` | 7.1, 7.3 | many steps, for a list of inputs; `state.watch` also shows each state |
| `state.world` | | a program of `process.chyp` as a process: the world is its state |
| `state.through` (`lib/through.chyp`) | | a process whose state is one part of a larger state: `part.first`, `part.second`, `part.place`, `part.word` |

`lib/stateful_laws.chyp` proves what one step of each of them does (not of `state.simulated`), from the laws and `kleene`; so a program made by
`state.program` does what its process does (7.4 a), and the process can be read back from an imperative one (7.5). For a
whole trace this is proved one step at a time, and tested for lists of inputs. `examples/native/entered.chyp` is the
program of figure 7.1, one step for each line. In a native program, a program that `state.program` made is run by the interpreter, so it can't
take the world. It gives requests, and `interact` does them (see "Native programs").

`state.through` takes a part and a process on it, and gives the process on the whole. A part is a lens written as a value, the
pair (get . put) of two programs. So a counter can be written once, and keep its number in half of a pair, a place of an array
(`lib/array_part.chyp`) or a word of memory (`lib/memory_part.chyp`): see `examples/native/parts.chyp`. `lib/through_laws.chyp`
proves what one step does for any part, and that in half of a pair the other half stays as it is. `lib/through_apart.chyp` proves that
steps on the two halves can change order, and `lib/world_apart.chyp` that printing a text and writing to memory can: the world of a
program is such a pair. `theorems/worlds` has the general theorems. Arrays and memory are tested. Where an array has no such place, the process sees 0 and what it puts back is lost.

## Regular expressions as a language

`lib/regex/` has regular expressions as a language in the book's sense: programs, and an evaluator, `regex.match`. After each letter, a regex is
the regex for what may still come (Brzozowski's derivatives), so it is a process whose state is a program. `regex.smallest` turns one into its smallest
state machine, which is a program of the same language, and `regex.same` tells if two regexes match the same texts. It always answers, and `check` sees that.
No program can do that for programs of any kind (Rice's theorem).

    cd examples/regex
    byssus run swap.chyp regex.same 'regex.a * regex.b ; regex.or ; regex.star' '(regex.a;regex.star) * (regex.b * (regex.a;regex.star) ; regex.seq ; regex.star) ; regex.seq'
    n.1

- Proved, for all regexes and texts: what each kind does with a letter and with the empty text, and that `or` matches what one or the other matches
  (`examples/regex/meaning_proof.chyp`). When `regex.same` says 1, both match the same texts (`lib/regex/same.chyp`), if `smallest` keeps what a regex
  matches and doing it twice is doing it once. No regex matches the same texts as its `regex.swap` (`swap_proof.chyp`), which is what a language with
  programs that use their own text can't have.
- Only tested (`tests/test_regex.py`): those two rules about `smallest`, that a 0 from `regex.same` is right, and that `seq`, `star` and `machine` match what
  Python's do.

It is for single letters, has no reader for `(a|b)*`, and is written to be read, not to be fast.

## What a proof says

`X_proof.chyp` proves each definition of `X.chyp` from the source program's own
definitions and the laws, and proves `X_meaning`, for example
`power5 = n.5 * id ; power`. The proof search is not trusted. The chyp kernel
checks every step, also of the rewrites that a proof uses from imported files, and the
unmodified Chyp accepts the same steps: `tools/upstream_check.py` runs it without any code of byssus. Chyp alone is not enough, though, for a proof from this library's laws: from
`run_ite` it accepts x = y (`examples/unsound/x_is_y.chyp`). `byssus check` refuses that file, because it also refuses steps that erase a program that may not end. Chyp reads a file again for every import, and then
reports its names as "already defined", which byssus does not. The script lets it read each file once and hands the result to
all that import it (`--every-import` leaves that to Chyp too, with the same verdict, but slowly). As in Chyp, only a `rule`,
a `rewrite` or a definition can stand after `by`: to use a result in another proof, write
it as `rewrite name : a = b`, not as `theorem`.

Boxes that nobody uses are erased together: `by simp(+nodefs, +nobound, drop_n.0, copy_del_r)` is
Chyp's own `simp`, which applies these rules until none fits. It stops after 255 rewrites without
saying so, so longer runs keep single steps at the start. That erasing a definition is erasing its inputs is proved from
what it is made of (`rewrite drop_x86_sub64`), except where it calls itself or runs a program that is not known.

What remains on trust:

- the laws that `laws.chyp` imports and the arithmetic facts in proof files. They are run on 2,060
  inputs whenever a proof uses them, most of them near the numbers in the law. That is a test, not a proof: of 557 laws with one
  wrong box it finds all but about 1%. Where only one side of a law gives an answer, `check` refuses the law, unless both are known to end;
- that every program is a function: its result can be copied or discarded;
- termination. The proofs are equations. A specialized recursive program
  satisfies the same recursive equations as its source, which is weaker than
  proving that it stops exactly when the source does.

## What no prover can do

`examples/limits` proves chapter 5 of the book, and Gödel's two theorems. Chyp has equations only and cannot say "no program does this". So each file
has a box that takes any program that claims to do it, and makes a program that it gets wrong. The box can be run:

    byssus run examples/limits/halting.chyp halts.unlike quote.always     # a program that `always` ("everything ends") is wrong about

| File | Limit |
|---|---|
| `total_evaluator.chyp` | an evaluator that always answers is wrong about some program, so a language where all programs end cannot have its own |
| `halting.chyp` | no program tells which programs end |
| `rice.chyp` | a program that always answers yes or no about programs, and not always the same, tells apart two that do the same |
| `same.chyp` | no program tells which programs do the same |
| `goedel.chyp` | for any system of proofs that is right, there is a true sentence that it can neither prove nor refute |
| `goedel2.chyp` | "the system is consistent" is provable exactly when something false is |

What is taken on trust there, besides the laws of this library, is what the theorem says about the claim, such as "it always answers". The rule `cases` in
`truth.chyp` (what holds for yes and for no holds for every truth value) is tested in `tests/test_limits.py`. Three things to know:

- That the liar in `halting.chyp` never ends is not an equation. Proved is that its answer would be its own opposite (`liar_flips`), and that no value is (`flip_other`).
- `goedel2.chyp` holds for any "is provable" with the usual three conditions, which it assumes. That a proof checker written in Chyp meets them is not shown.
- `check` also says that running confirms `cases`, but its random inputs are hardly ever programs. The test uses programs, with some that never end.

## Limits

- `stop` on known data is left for when the specialized program runs, since it may be in a
  branch that is never taken. `checked` cannot be written out in a specialized program.
- A loop that never ends on the known data becomes a loop in the result, which never ends when it is reached. The supercompiler gives up
  working it out after 30,000 calls or 8,000 calls inside one another. A known number written out by a loop, one function for each value, is
  given up after about 64 values going up or 256 going down, and becomes an input. A number that never stops growing inside one
  known computation (`x` times `x` again and again) is not cut off before that.
- A call that can recur becomes a function, and the program that made the call forgets what is known about the result. `specialize --runs` supposes
  that the program surely runs, and works such calls out in place, as long as no unknown test decides on them. A program whose inputs
  are all known then becomes its answer. Its result is tested, not proved:
  the proof search still looks for a proof, but as a rule finds none, and then compares both programs on sample inputs.
  In chyp this is `smix.runs`. With `--runs` and `--whole`, inputs of a function and parts of a state that nobody reads are left out, if
  that makes the program smaller (`lib/compiler/unread.chyp`).
- Proofs cover programs that `specialize` writes out. The self-applied compiler
  and compiler generator are tested, not proved.
- Programs that take quoted programs apart, or definitions with several outputs
  that stay as calls, are specialized but not proved.
- Proof checking slows down with program size: the factorial example takes about 4
  seconds, a two-call Fibonacci about 20.

## Layout

What is not about a processor is at the top, of `byssus/` and of its `prelude/`. What is about x86-64 is in the folder `x86/` of both.

| in `byssus/` | |
|---|---|
| `inputs.py` | inputs of `run` and `specialize`, read as chyp diagrams |
| `kernel/` | chyp's proof checker with small changes, listed there |
| `loader.py`, `coding.py`, `walk.py`, `runtime.py`, `values.py` | diagrams to programs (in Chyp: `lib/compiler/coding.chyp`), and those to Python |
| `export.py`, `written.py`, `finish.py`, `unread.py`, `specialize.py`, `prove.py`, `proving.py`, `diagram.py` | write specialized programs as chyp (in Chyp: `lib/compiler/finish.chyp`, `lib/compiler/proving.chyp` and what they import), and find the proofs |
| `checking.py` | checks proofs as `kernel/` does (in Chyp: `lib/compiler/checking.chyp`), for programs without Python. `byssus check` asks `kernel/` |
| `rewriter.py`, `accumulate.py` | apply rules until none matches, and keep the steps; make loops that way |
| `check.py`, `ends.py` and `follow.py`, `mutate.py` | check files; find which programs are known to end; break files to test their tests |
| `python/` | files in Python for the commands: `translator.py` is made by `examples/from-python/make.py` |
| `files.py`, `link.py`, `cli.py`, `boot.py` | program directories, the Python decorator, the commands, starting QEMU |
| `x86/registers.py`, `syntax.py`, `decode.py`, `draw.py` | from assembly to a diagram: names, text, instructions, wires |
| `x86/optimize.py` | apply the rules to it, with `memory.py`, `choices.py`, `multiples.py`, `xors.py`, `ranges.py`, `paths.py` and `overlap.py` for the rules of those names, `frame.py` for what a function reads and stores outside its own stack, `given.py` for what the caller says, and `idioms.py` for those that are tried last |
| `x86/convention.py` | which register each argument is in, read from `sysv_args6` in `x86/control/sysv.chyp`, and for Linux from `x86/system/convention.chyp` |
| `x86/emit.py` | from that diagram to assembly |
| `x86/placing.py`, `x86/lines.py` | for `optimize` and `compile`: which register or place on the stack each number is in, and the text of the moves that this takes |
| `x86/native.py`, `pieces.py`, `select.py`, `write.py`, `program.py` | from a chyp program to assembly: cut it into pieces, pick instructions, write them, add the start. `dividing.py` makes the theorems about known divisors |
| `known_main.py` | `optimize FILE.chyp main ...`: a whole program for known arguments |
| `x86/assembly.py`, `execute.py`, `build.py`, `discover.py` | the commands `optimize` and `equal`, `execute`, `compile`, `discover` |
| `x86/counter.py` | `execute --counter`: from assembly to a list of instructions for `processor.chyp` |

| in `prelude/` | |
|---|---|
| `run.chyp`, `laws.chyp` | all basic boxes and their laws: they only import `pure/` and `machine/`, see "Pure and machine" |
| `bits.chyp`, `loops.chyp`, `category/numbers/` | whole numbers, bits, and the laws of loops |
| `supercompiler.chyp`, `mix.chyp`, `turchin_laws.chyp`, `computer_laws.chyp`, `category/traced/fixpoint.chyp`, `stateful.chyp`, `stateful_laws.chyp`, `array.chyp`, `array_laws.chyp` | programs about programs, processes with a state, and arrays |
| `processor.chyp`, `processor_known.chyp`, `processor_laws.chyp` | a processor as a process: the program counter is part of its state |
| `list.chyp`, `list_laws.chyp`, `string.chyp`, `string_laws.chyp`, `file.chyp`, `app.chyp`, `io.chyp`, `net.chyp`, `interact.chyp`, `interact_app.chyp` | for apps: strings, files, other programs, and a program and the world as processes |
| `unify.chyp`, `unify_laws.chyp` | unification of terms, and what is proved about it |
| `regex/` | regular expressions as a language, see that section |
| `process.chyp`, `system.chyp`, `native.chyp`, `heap.chyp`, `interpreter.chyp`, `jit.chyp`, `array_native.chyp` | native programs |
| `constant.chyp` | `worked.out`: a value that `byssus compile` works out itself and writes in the program, such as a large table |
| `x86.chyp`, `x86/` | one folder for each group of instructions, see "What there is of x86-64" |
| `x86/pick.chyp`, `x86/pick_checked.chyp`, `x86/optimize.chyp` | the rules of all groups that pick instructions, and those that optimize, in their order |

In `x86/`, each file of instructions imports the one before it, and `x86.chyp` the last one. Chyp's own checker reads a file again for every
import, and then says that its rules are already defined; this way the instructions alone bring nothing twice.

Tests: `python -m pytest`.

Some functions of byssus are written twice, in Python and in chyp, with the decorator in `backed.py`: those in
`shapes.py`, `numbers.py`, `partly.py`, `x86/moves.py`,
`x86/spans.py`, `x86/decide.py`, `x86/plan.py`, `x86/users.py`, `x86/places.py`, `x86/terms.py`, `x86/known.py`, `x86/parted.py`, `x86/alike.py`, `x86/sums.py`, `x86/holding.py`, `x86/lineup.py`, `x86/layout.py`, `x86/placing.py`, `x86/walks.py`, `follow.py`, `coding.py`, `unread.py`, `written.py`, `finish.py`, `proving.py`, `checking.py`, `reading.py`, and two in `loader.py`, with `prelude/compiler/shapes.chyp` and so on. Python
runs, unless `BYSSUS_BACKEND` is `chyp`, or `both`: then the answers are compared, as in the tests.
