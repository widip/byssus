# byssus

[widip.github.io/byssus](https://widip.github.io/byssus/)

    git clone https://github.com/widip/byssus && cd byssus && python3 -m venv .venv && . .venv/bin/activate && pip install .

For the program without the examples and the proofs, `pip install byssus` in an environment of its own is enough.

**Write programs as diagrams. Keep the proof.** byssus compiles string diagrams, in plain text files, to small Linux
programs. When it specializes a program, turns a recursion into a loop or picks an instruction, it writes the proof, in
[Chyp](https://github.com/akissinger/chyp), by Aleks Kissinger, a theorem prover that you can also run without byssus.

**Assembly is a source language too.** x86-64 assembly from gcc, from clang or written by hand is read as the same kind of diagram as a Chyp program. byssus can
[optimize it](#byssus-also-optimizes-what-gcc-wrote), fix its inputs, prove two functions equal, run it step by step, and write assembly again, with the proof.
It reads the whole-number instructions that compilers use most, and refuses the rest with the line and the reason.

A program can be a normal command line tool. [`todo.chyp`](examples/native/todo.chyp) keeps a list in a file, in about 100 lines:

    $ byssus compile examples/native/todo.chyp
    $ examples/native/build/todo buy some bread
    $ examples/native/build/todo
    1. buy some bread

[`echo.chyp`](examples/native/echo.chyp) is small enough to show here. It writes every line that it reads, in 184 instructions:

    def echo = read.line ; copy * id ; (id * n.0 ; lt) * quote.echo.end * quote.echo.line * cons ; branch
    def echo.line = unpair ; copy * id ; id * (n.1 * read.room * id * id ; write) ; (id * n.4095 ; lt) * quote.echo.newline * quote.same * id ; branch ; echo
    def echo.newline = n.10 * id ; write.char
    def echo.end = snd
    def main = no.arguments ; echo ; exit.zero

`branch` picks one of two programs and runs it.

![echo.line as a string diagram: it writes the line, ends it unless it was too long to read at once, and starts again](docs/images/echo-line.svg)

A [hello world](examples/native/hello.chyp) is one line, and [`greet.chyp`](examples/native/greet.chyp) asks for a name first. `import lib.io` has a box for each end of
C's `main`, and for printing and reading a line:

    def greeting = (s.hello_ ; string.text) * id ; list.join         # "Ana" -> "hello Ana"

    def main =
      no.arguments                                                   # world
      ; (s.what_is_your_name ; string.text) * id ; ask.line          # the answer, world
      ; greeting * id ; put.line                                     # world
      ; exit.zero

A folder is a program too. [`examples/search`](examples/search) holds only the code of a file searcher, in Chyp:

    $ byssus run examples/search -n '^def main' examples/native

The first run compiles the searcher, in about a minute. Later runs start the program that was kept. The searcher gives the lines that ripgrep gives, and in the
searches that we timed on the Linux sources it was faster than ripgrep: numbers and limits are [there](examples/search).

Other examples: a [small web server](examples/native/serve.chyp),
[questions to a SQLite database](examples/native/query.chyp), and
[a small part of Python](examples/from-python), which `byssus run` and `byssus compile` take as it is.

byssus doesn't try to bring a library for everything. Its own library is for what can be stated, and in part proved, about
diagrams: laws, loops, arrays, instructions. For the rest, a program calls what is installed: a box `clib.sqlite3.sqlite3_open` is a
function of a C library, and `app.start` runs another program. What they do is an assumption. Strings, files and the network are
thin layers over Linux, tested but not proved.

## Try it

Install byssus with the line at the top. It needs Python 3.10 or later and is tested on Linux only: on Windows, use WSL. Native programs also need `as` and `ld`, on x86-64 Linux.
The line makes an environment of its own in `.venv`, because Ubuntu and Debian don't let pip install outside of one. There it needs `apt install python3-venv` first.
The commands below are for the folder of the clone, and in a new terminal `. .venv/bin/activate` comes first.

To remove byssus, delete the clone and `~/.cache/byssus`, where compiled programs, checked proofs and what byssus knows of its own files are kept.

    byssus new hello                           # a program directory, with AGENTS.md for coding agents
    byssus run hello/hello.chyp scale n.3 n.4  # n.13
    byssus check hello                         # errors, proofs, and what they rest on

Or paste this into your coding agent:

    Install byssus from https://github.com/widip/byssus, run `byssus new hello`, and read hello/AGENTS.md.

This is a step of `power`, which runs one of two programs, drawn with
`byssus draw examples/basics/power.chyp power.step`:

    def power.step = copy ; ((fst ; id * n.2 ; mod) * quote.power.odd * quote.power.even ; ite) * id ; run

![power.step as a string diagram](docs/images/power-step.svg)

`;` is "then" and `*` is "beside". There are no variables: a wire is used once, and `copy` splits it. For a proof, `byssus draw`
writes a page with one diagram for each step. `--in` draws it in one of Peter Selinger's graphical languages for monoidal categories; the manual lists the five.

## One file, without Python

    mkdir -p ~/.local/bin && curl -fLo ~/.local/bin/byssus https://github.com/widip/byssus/releases/download/v1.1.0/byssus-linux-x86_64
    chmod +x ~/.local/bin/byssus && ~/.local/bin/byssus

`byssus` is also one native program of about 3.0 MB for Linux on x86-64 that needs nothing installed, written in Chyp ([`examples/shell`](examples/shell)):

- `byssus` opens a live shell, and `byssus FILE.chyp` opens it with a file. It runs what you type, and loads the file again when you save it.
- `byssus run FILE NAME INPUTS` runs a definition, and `byssus FILE -c DIAGRAM` one line, for scripts and agents.
- `byssus specialize FILE NAME INPUTS --as NEW --no-proof` writes the same file as the Python part, without Python. With a proof it needs the Python part, and says so if that isn't there.
  Large results can take half a minute or more, longer than in Python.

`check`, `compile` and the other commands need the Python part, which is what the line at the top installs. The native program starts it when it is there.
It is tested, not proved, and tried on Linux 6.18 only. Numbers in it have 64 bits. The Python part goes on with larger ones, and is what the tests compare the interpreter with.
A sum that `wrap` cuts to 64 bits has to fit in 64 bits before, or the native program stops with a message.
A program that looks inside another one, with `body` or `fst`, may see it written in another way there than in Python. The supercompiler does look, so the programs that it makes there can be larger; they give the same answers.

## Make the same files again

Every file of a release has its SHA-256 in `SHA256SUMS`, and `python tools/release.py --check SHA256SUMS` in a clone of the tag makes the source archive, the package
and the searcher again and compares. It leaves out two files: the long proofs, which a search found and Chyp checks, and the native `byssus`, which takes about ten minutes to build on four processors, and 8 GB of memory.

## What byssus does

| | |
|---|---|
| `check` | errors, proofs, and what is taken on trust; `--json` for tools |
| `run` | run a folder with a `main` as a program, or one definition of a file |
| `laws` | whether a program keeps the laws that you wrote, in one line; `--seal` refuses changed laws, so a coding agent can't change them unseen |
| `draw` | a definition as SVG, a proof step by step |
| `moves` | a proof as a diagram and the rules that fit it, to choose the next step from; `--page` for the mouse |
| `compile` | make a Linux program, without libc. `--release` runs the strongest supercompiler first. Calls that stand side by side are shared over the cores; `--threads 1` turns that off |
| `specialize` | fix the first inputs, with a supercompiler that is itself a chyp program |
| `mutate` | break a program on purpose, to see whether its tests notice |
| `optimize` | rewrite x86-64 assembly, from any compiler or by hand |
| `equal` | prove two assembly functions equal, such as gcc's and clang's |

`loop`, `execute`, `discover` and `asm` are in the [manual](docs/manual.md), with all details and limits.

## byssus also optimizes arbitrary assembly

The function can come from any compiler, or from you. byssus refuses what it can't read, such as an instruction it doesn't know.

Here is `power(n, x)` from `gcc -O0`, 27 instructions with a loop, for `n = 5`:

    $ byssus optimize examples/assembly/power.s power 5 --as power5
    wrote examples/assembly/power5.chyp: 6 boxes, after 915 rewrites
    wrote examples/assembly/power5_proof.chyp, and checked it: power5 = n.5 * id ; power
    wrote examples/assembly/power5.s: 5 instructions, which mean the same when read back

![power5 as a string diagram: the input is copied, squared twice, and multiplied by itself once more](docs/images/power5.svg)

```asm
movq  %rdi, %rax
imulq %rax, %rax
imulq %rax, %rax
imulq %rdi, %rax
ret
```

`gcc -O3` finds these instructions too, when it knows that n is 5. gcc doesn't give you the proof.

`equal` compares two functions, `asm` draws one, and `execute` runs a whole program with a `_start`, one step per
line. [What byssus reads](docs/manual.md#what-there-is-of-x86-64) is a part of x86-64: no floating point, few vector instructions. For an idea of how large a part:
of the 130 functions of zlib 1.3.1, compiled by `gcc -O2`, byssus reads 37. 58 call a function of another file, 14 jump to a
computed address, 14 are too large or carry large tables, and 7 have an instruction that byssus doesn't know.

## What is proved, and what is not

| | |
|---|---|
| **Proved**, step by step, from the rules | An optimized, specialized or looped program equals its source, when byssus writes a `_proof.chyp` for it. The choice of each instruction in `compile` |
| **Tested**, not proved | The rules that proofs start from: `check` tries nearly all of them, each on about 2,000 inputs, and names the few that it can't run; z3 proves many of those about numbers. Reading and writing assembly. How `compile` takes a program apart into instructions; registers, the stack and memory, though for each program it compares its diagrams with the source, and its assembly with the diagrams. `jit`, `--release`, `specialize --whole`, the file searcher and the native `byssus` |
| **Assumed** | The proof checker, Python, the assembler, Linux and the processor. What C libraries and other programs do. That a program stops, where a proof doesn't need it: proofs are equations |

Eleven theorems stand in the library as rules without their proofs: seven about unification (`unify_laws.chyp`) and four about products of matrices
(`array_laws.chyp`). The proofs, 1.7 MB, are `byssus-proofs` in the [release](https://github.com/widip/byssus/releases/latest), with a script that gives them to Chyp, and one
that compares what they prove with the rules here. If you don't check them, count those eleven as assumed. The theorems about unification are also in
[`theorems/unification`](theorems/unification), where running the text of a program is proved too, and eight known theorems are granted.

A proof is about the `.chyp` text. The program file comes from the same text by steps that are partly tested only, so a fault in the compiler can still make
a wrong program. Among those that we found and fixed just before this release: loops with six or more values, a choice that compares
with a number beyond 32 bits, and work shared over the cores could give a wrong answer.

Erasing a program that never ends is enough to prove 0 = 1, so `byssus check` refuses that unless it can see that the program ends:
[`examples/unsound`](examples/unsound/zero_is_one.chyp). A way to 0 = 1 that `check` accepts is a bug, and we want to know.

**1.1.0 and 1.0.0 have such bugs.** They say `ok` to a proof of 0 = 1 that uses a wrong rule of an imported file, also with `--strict`, in four cases: a blank after the rule's name, as in `rule(mine )`; `simp()`
with a rule whose name ends in `_def`; a proof there that uses itself; and two statements in the imported file where the second one doesn't start a line. Until 1.2.0, run `byssus check` on each file of your own that a proof imports too.
That shows the wrong rule in the first three cases, not in the last: for that one, look that every statement starts its own line. 1.0.0 also takes some programs to end that never do: use 1.1.0.

**The library's laws need that refusal.** With Chyp alone, x = y follows from them: [`x_is_y.chyp`](examples/unsound/x_is_y.chyp) proves it, through `run_ite`, a law about running one of two programs. Chyp accepts
that file and `byssus check` refuses it. So a proof from these laws needs both: every step right, and no step that erases a program that may not end.

## Check the steps with Chyp

You need Python, git and this repository. byssus doesn't have to be installed: the proofs go to
[Chyp](https://github.com/akissinger/chyp), which we didn't write. In the folder of this repository:

    python3 -m venv /tmp/check && . /tmp/check/bin/activate && pip install lark
    git clone https://github.com/akissinger/chyp /tmp/chyp
    PYTHONPATH=/tmp/chyp python tools/upstream_check.py examples/*/*_proof.chyp examples/linux/*_run.chyp

Chyp accepts every step of the 16 files. It takes a few minutes on 4 cores. The script lets Chyp read each file once and hands the result to all that import it; Chyp judges every step. With `--every-import`
Chyp reads the imports itself, again for each one, which takes about 40 minutes. For each file it says what is proved and how many rules that takes on trust. `--rules` prints them,
and they are for you to judge: a proof is as good as its rules. Chyp doesn't look for steps that erase a program that may not end, and the library's laws need that (see above), so give the files to
`byssus check` too. It accepts 15 of the 16. It refuses `examples/from-python/isomorphism_proof.chyp`, which erases programs that it can't see end: that they do is assumed there. A rule such as `power5_spec` only gives a name to what the proof is about.

The [script](tools/upstream_check.py) is ours, and short enough to read. Chyp judges the steps. The script gives it the imported files too,
because Chyp uses their results without checking them, and it refuses a proof that isn't about the definitions in the `.chyp` file beside it.
What stays outside: that `power5.s` says the same as `power5.chyp`, and that `power.chyp` says the same as gcc's `power.s`. byssus reads and
writes assembly, and that is tested, not proved.

## Why x86-64

Because the proof can then reach the instruction. `imulq` is a box with a definition, and choosing it is one rewrite rule. It is also
what gcc and clang give us to read, so `optimize` and `equal` work on real compiler output, and the tests run it on a real processor.

It is the only target so far because it is the processor that byssus is developed and tested on, and we took one all the way down
before trying a second. Chyp, `run`, `check`, `specialize` and the general laws don't depend on it. About half of the Python and two fifths of the
library's rules do.

| | What it would give | Where the proof stops | What it takes |
|---|---|---|---|
| **x86-64**, now | what is above, on one kind of processor | at the instruction. Registers, memory and the assembler are outside | done, for whole numbers |
| **C** | every processor, and the optimizer of gcc or clang | at the C text. You trust a C compiler, unless it is [CompCert](https://compcert.org), and our reading of C, where some overflows are undefined | a writer for C. Probably the least work. `optimize` and `equal` would still need assembly |
| **LLVM or WebAssembly** | many processors, and browsers | at that code. You trust what compiles it | the same as C, with fewer undefined cases in WebAssembly |
| **ARM64 or RISC-V** | other machines, such as today's Macs | at the instruction, as on x86-64 | instructions and their rules, a compiler that separates the general steps from x86, system calls, and ARM or RISC-V versions of the optimizer's rules |

None of the others has been started. With C, the interesting part would be somebody else's compiler, and that is the part we want to see proved.

## Limits

Native programs are for Linux only. No floating point, few vector instructions. `optimize` takes one function at a time, and the example above takes
about 15 seconds. This is a young research tool: don't build anything on it that matters.

Most of the code was written by an AI, Claude, directed by a person.

## The theorems

[`theorems`](theorems) is a library of pure mathematics in Chyp, like mathlib for Lean but small: 217 theories and 5,440 theorems about logic, relations, programs,
programs with a state, sets, orders, algebra and categories. People read what is assumed and what is stated. 79 known theorems and one conjecture, Goldbach's, are [granted](theorems/granted): assumed, each with its source, and not proved by us. Chyp reads the proofs. It doesn't need byssus, and byssus doesn't need it. One of the known theorems, that a whole number is known by its binary digits, is in byssus's own library too: two laws about turning bytes round rest on it.

## The name

Byssus is the thread that mussels make to hold on to rock.

## Owner, licence and what we use

byssus is a project of [WIDIP LLC](https://widip.llc), under the [Apache License 2.0 with LLVM Exceptions](LICENSE). Programs that you make with byssus are yours: they don't have to carry its licence.

Not WIDIP's:

- **[Chyp](https://github.com/akissinger/chyp)**, by Aleks Kissinger, Apache 2.0. Its proof checker is copied into `byssus/kernel`, with the changes listed
  [there](byssus/kernel/README.md).
- **[rapidhash](https://github.com/Nicoshev/rapidhash)**, by Nicolas De Carli, MIT. One header and its assembly, in `examples/rapidhash`.
- **[lark](https://github.com/lark-parser/lark)**, MIT, is the one Python package that byssus needs. `as` and `ld`, of
  [GNU binutils](https://www.gnu.org/software/binutils/), GPL 3, make native programs. Neither is included.

[THIRD-PARTY.md](THIRD-PARTY.md) has the whole list. The ideas are from [Programs as Diagrams](https://arxiv.org/abs/2208.03817), by Dusko Pavlovic.
