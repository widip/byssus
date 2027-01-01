# Writing chyp programs in this directory

A program is a set of `.chyp` files. Every wire carries one value: an integer, a
symbol, a pair, or a program. Check after every edit, and run what you wrote:

    byssus check .                             # your files; --lib checks the library too
    byssus run hello.chyp scale n.3 n.4        # n.13

To write a program that reads or prints text, read "Programs that read and print" first.

**Think in diagrams, not in text.** A term is one of many ways to write a diagram down: what counts is which box is wired to
which. So look at the diagram before you change it, and again after:

    byssus moves hello.chyp scale              # its boxes and wires, and the rules that fit
    byssus draw hello.chyp scale               # the same as a picture, scale.svg

When you explain a program or a proof to a person, show the picture, and say which boxes you mean.

## The language

`;` is "then", `*` is "beside", and `*` binds tighter. `id` is a plain wire,
`sw` swaps two, `sw[2, 0, 1]` sends input 2 to output 0, and so on.

    import lib.run                  # the operations; `import lib.laws` for proofs too

    gen n.10 : 0 -> 1               # constants must be declared: n.10, n.m1 (minus 1),
    gen s.red : 0 -> 1              # s.red (a symbol), quote.f (the program f)

    def double = copy ; add         # copy : 1 -> 2, del : 1 -> 0

Operations: `add sub mul div mod eq lt` (2 -> 1), `cons` (2 -> 1), `fst snd pairp`
(1 -> 1), `assoc` (key, list of pairs -> value or 0), `ite` (test, x, y -> x, or y
when the test is 0), `run` (program, input -> output). They never fail: what is
not a number counts as 0 in a sum, so adding a pair and 5 gives 5, and `fst` of a number
is 0. A crossed wire gives no message, so look at the wires with `byssus moves FILE NAME`, and run each definition on a small input. `let` names a diagram without making it a
definition.

A pair is `n.1 * n.2 ; cons`, and a list is pairs that end in 0:
`n.1 * (n.2 * (n.3 * n.0 ; cons) ; cons) ; cons`. Comments write `(a . b)` for the
pair of a and b. The inputs of `byssus run` are diagrams too, with no wire coming
in, and answers are printed the same way:

    byssus run hello.chyp scale n.3 'n.1 * n.2 ; add'

Constants need no `gen` there.

**Wires are used exactly once.** Copy a wire to use it twice, `del` it to drop it.
With several values around, pack them into a pair and take parts with `fst` and
`snd`; it is easier to get right than a long `sw`. Diagrams that nearly every program
needs have names in `lib/pure/wires.chyp` and `lib/machine/common.chyp`;
`import lib.app`, `lib.list` or `lib.machine.common` brings them, so don't define these names again:

| name | what it stands for | wires |
| --- | --- | --- |
| `unpair` | `copy ; fst * snd` | `(a . b)` to a, b |
| `unpair3` to `unpair7` | the same again on the last wire | `(a . (b . c))` to a, b, c |
| `pair3` to `pair7` | `id * cons ; cons` | a, b, c to `(a . (b . c))` |
| `copy3`, `copy4` | `copy ; id * copy` | a to a, a, a |
| `branch` | `ite * id ; run` | question, f, g, x to what f gives for x, or g if the question gives 0 |
| `is.zero` | `id * n.0 ; eq` | a to 1 if it is 0, else 0: also "not" |
| `list1`, `list2` | `id * n.0 ; cons` | a to the list `(a . 0)`; a, b to `(a . (b . 0))` |

**Branches are quoted programs.** Choose one, then run it on the input:

    def abs = copy ; (id * n.0 ; lt) * quote.neg * quote.same * id ; branch

A quoted definition has one output. With two inputs it takes a pair apart by itself: `run`
gives `def plus = add` the parts of `(a . b)`, and three inputs get `(a . (b . c))`. Branches chosen this way are only run when
chosen. A plain `ite` between two computed values computes both.

**Recursion** needs a forward declaration: `gen fact : 1 -> 1`, and
`gen quote.fact.step : 0 -> 1` for its branches, above the `def`s.

A result that is thrown away may never be computed.

## Programs that read and print

A hello world, `hello_world.chyp`:

    import lib.io

    gen s.hello_world : 0 -> 1

    def main = no.arguments ; s.hello_world * id ; put.text ; exit.zero

`byssus run hello_world.chyp --` compiles it and runs it. `main` takes argc, argv and the world, and gives `(status . world)`. The world is one
wire that goes through every box that reads or prints. `lib/io.chyp` has a box for each end of `main`, and for what is between them:

| C | box | wires |
| --- | --- | --- |
| `int main(void)` | `no.arguments` | argc, argv, world to world |
| `int main(int argc, char **argv)` | `app.arguments` | the same to texts, world (without the program's name) |
| only `argv[1]` | `first.argument` | the same to text, world |
| `argv[1]`, `argv[2]` as numbers | `one.argument`, `two.arguments` | the same to one or two numbers, world |
| `return 0;` | `exit.zero` | world to `(status . world)` |
| `return n;` | `exit.status` | number, world to `(status . world)` |
| `return trouble != 0;` | `exit.trouble` | trouble, world to `(status . world)` |
| `puts`, `printf("%d\n", n)` | `put.text` (a symbol), `put.line` (a text), `put.number`, `put.value` | what to print, world to world |
| `getline` | `get.line`, or `get.lines` for all that is left | world to text, world |
| a question, then `getline` | `ask.line` | text, world to text, world |

`import lib.io` also brings `lib.app`: text, lists, files, arguments and other programs. This one, `count.chyp`,
prints how many words a file has:

    import lib.io

    gen s.words : 0 -> 1

    # string -> the text to print
    def report =
      string.words ; list.size ; string.show        # how many, as text
      ; id * (n.32 * (s.words ; string.of) ; cons)  # that, and " words"
      ; list.join

    def main =
      first.argument                                # the name of the file, world
      ; app.read                                    # trouble, what is in the file, world
      ; id * (report * id ; put.line)               # trouble, world
      ; exit.trouble                                # (exit status . world)

    byssus compile count.chyp && build/count some.txt        # 12 words
    byssus run count.chyp -- some.txt                        # the same in one step; `byssus run .` for a directory
    byssus run count.chyp report 's.one_two ; string.text'   # any part runs alone, without compiling

- **Text** is the list of its characters, so the boxes for lists work on it, and 0 is the empty text. `s.not_found ; string.text` is
  "not found", `n.33 ; string.one` is "!", and `s.Hello ; string.of * n.33 ; list.add` is wrong: write `(s.Hello ; string.of) * n.33 ; list.add`.
- `lib/string.chyp`: `string.show` (number to text), `string.number` (text to `(1 . number)`, or 0), `string.words`, `lines`, `split`, `merge`,
  `find`, `has`, `starts`, `replace`, `trim`, `upper`, `lower`, `before`, `sort`.
- `lib/list.chyp`: `list.size`, `at`, `take`, `skip`, `join`, `add`, `turn`, and with a program `map`, `keep`, `fold`, `sort`, `each`. The program
  comes first: `quote.double * id ; list.map`. To give it something more, fix its first input: `(quote.scale * n.3 ; pev) * id ; list.map`.
- `lib/app.chyp`: `app.arguments`, `print`, `complain`, `input`, `read`, `save`, `append`, `list`, `start`. The top of the file says what goes in and out.
- Take names of your own: every file that you import shares its names, and `print`, `number`, `show` and `read.line` are taken.
- Start `main` with a box that takes argc and argv, and end it with one that gives the status. Don't write `del * del * id` or `n.0 * id ; cons`
  there: `no.arguments` and `exit.zero` say what they are for.
- Write long definitions with one step per line and what is on the wires behind it, as above.

## Files

`lib/` has the operations, laws and rules that come with byssus. Your programs go
next to it. `import power` reads `power.chyp` next to the file you check, and
`import lib.run` reads `lib/run.chyp`, and `import lib.x86.shift.instructions` reads `lib/x86/shift/instructions.chyp`. That is also how a file in `lib/` imports:
always as seen from the folder of the program. An import shares its names.
Don't use `import power as p`: in Chyp, nothing can refer to the names that it gives.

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

## Proofs

A proof is a walk from one diagram to another. Each step finds the left side of one rule at one place in the diagram and puts the
right side there:

    import lib.laws

    def double = copy ; add

    rewrite double_copy :
      double ; copy
      = copy ; add ; copy by double_def
      = copy ; copy * copy ; id * sw * id ; add * add by copy_add

One step is one use of one rule at one place: two uses are two steps, and opening `f` leaves the definitions inside it closed.
Only the wiring counts, so `sw` and the order of `*` and `;` need no step of their own. The outputs of a `copy` do have an order:
to exchange them is a step, `copy_comm`. `-name` uses a rule backwards, `def f` gives the rule `f_def`, and a `rewrite` can be used as
a rule (a `theorem` can't), so prove a part that you need twice on its own,
such as `add * add ; add = id * sw * id ; add * add ; add`.

| rules | what they say | import |
| --- | --- | --- |
| `copy_add`, `copy_mul`, `copy_cons` | `add ; copy = copy * copy ; id * sw * id ; add * add` | `lib.laws` |
| `copy_comm`, `copy_assoc` | `copy ; sw = copy`, and three copies in either order | `lib.laws` |
| `copy_del_l`, `copy_del_r`, `del_add` | a copy that is thrown away, a result that is thrown away | `lib.laws` |
| `fst_cons`, `snd_cons`, `unpair_cons` | `cons ; copy ; fst * snd = id * id` | `lib.laws` |
| `regroup_mul`, `regroup_add` | `id * add ; add = add * id ; add` | `lib.laws`, `lib.loops` |
| `turn_add`, `turn_mul` | `add = sw ; add` | `lib.loops` |

For others: `grep -rnE '^(rule|rewrite) .*add' lib/`.

**Look at the diagram** when a step does not hold, when you don't know which rule comes next, or when more than about four wires are around.
Put in the file only the steps that you are sure of, or none (`rewrite scale_copy : scale ; copy`), and ask

    byssus moves hello.chyp scale_copy --to 'mul ; id * n.1 ; copy * copy ; id * sw * id ; add * add'

It shows the diagram after the last step as a table of boxes and wires, and every imported rule that fits, with the boxes that it replaces and the
diagram that it gives. `--near 3,4` keeps the rules that replace those boxes, `--by=-double_def` only that rule, and `--take 2` writes
move 2 of the same list into the file, with the wires right. Repeat until a move says `REACHES IT`.

With `--to`, `moves` also says what kind of law is missing, by comparing the two diagrams as drawings in Selinger's graphical languages:

- "Another drawing than the goal": the proof needs a law about what the boxes do, such as `regroup_add`, or the definition of a
  program that calls itself. Look for that one first.
- "The same drawing as the goal": only laws that copy or erase something, and definitions, are left. Choose moves marked `same drawing`: the others lead
  away. Or add `--finish`, which writes all the steps that are left. That can be more steps than needed, and `byssus check` still decides.

So a proof often needs only its laws by hand, such as `regroup_add`: write those steps, and let `--finish` do the copying, erasing and opening.

To see it, or to show it to a person: `byssus draw FILE RULE --in computer` draws both sides of a rule side by side, where boxes move freely through the dots of
`copy` and `del`. `--in center` moves only the dots, and `--in loops` draws a recursion as a wire that goes back.

Compare both ends before you start. Often it works to open definitions (`f_def`), move copies towards the inputs (`copy_add`),
regroup, and close the definitions (`-f_def`).

A person can do the same with the mouse: add `--page`. Each step is written to the file, and the page follows the file, so you can both work
on one proof. `byssus draw hello.chyp scale_copy` makes a page with a picture of every step, to show what you proved.

`byssus check` has the chyp kernel verify every step. A `rule` is an axiom: `check` runs both sides on sample inputs,
rejects it if they differ, and lists it as "assumes" if it cannot be run. That goes
for every rule that a proof uses, also from an imported file. Samples can miss a false rule, and one false rule proves anything, so
`check` names the rules of yours that a proof rests on ("only if these rules hold"), and `check --strict` exits with 1 for them. Prove
things instead of adding rules.

A rule `f ; del = del` holds only if `f` ends on every input. `check` refuses it for a program "not known to end": one that calls
itself without a smaller input, or runs a program from its input. Test `0 < n`, not just `n`, before calling with `n - 1`: numbers can be below 0.

To prove something for every n or every list, `import lib.category.numbers.induction` and use the rule `induction_nat` or
`induction_list`. The top of that file says how.

## Do your tests notice mistakes?

    byssus mutate power.chyp --test 'python tests.py'

makes small changes to `power.chyp` in a copy, one at a time, and runs the command for each. It must fail when
something is wrong. What it lists at the end as "a test is missing" is a change that gives another answer and that
no test noticed: add a test for the input it shows. Without `--test` it runs `byssus check .`, for rules and proofs.

## Specializing

    byssus specialize power.chyp power n.5 --as power5

writes `power5.chyp`, the program with its first input fixed to 5, and
`power5_proof.chyp`, a proof that it is `n.5 * id ; power`. Do not edit either;
run the command again when the source changes. If it says NOT PROVED, treat the
result as untrusted. Inputs that are left arrive as one nested pair.

With `--runs`, calls that only need known inputs are worked out to the end, instead of
staying as functions. This may never end if the program does not, and the result is
tested, as a rule not proved.

## Assembly

    byssus optimize power.s power 5 --as power5

draws the function `power` of an x86-64 file (`gcc -S`) as `power.chyp`, fixes
its first argument, rewrites it with the rules in the folders of `lib/x86/`, and writes
`power5.chyp`, `power5_proof.chyp` and `power5.s`. To optimize more, add a rule
to the one of its kind (left side: what to look for) and check that file. A rule must
make the diagram simpler, or the rewriting never ends.

For a function that reads memory, add `--pointer N` (argument N is the pointer).
`byssus equal A.s f B.s g --as same` proves that two functions give the same answers.

    byssus execute hello.s

runs a whole Linux program that only uses the system calls write and exit. It
writes `hello.chyp`, with one definition per line, and `hello_run.chyp`, a proof
with one step for each line that was executed.

## Native programs

A file with `import lib.process` and a `main` can become a Linux program:

    def main = two.arguments ; power * id ; print

    byssus compile power.chyp        # then: build/power 5 3

A definition from numbers to a number can also become a function that C calls, without a `main`: `byssus compile FILE NAME` writes `build/NAME.s`, which
says at the top how to declare it in C, and `build/NAME.o`. `run`, `check`, `draw`, `specialize` and `compile` also take a `.py` file with whole numbers, pairs, `if`,
loops, `return` and `print`, and refuse the rest with a reason.

`must.equal` (2 -> 1) gives a value if both inputs are the same, and stops the program if not.

`main` takes argc, argv and the world (memory and what was printed) and gives
(status . world). Pass the world on; there is only one. `print` (a number), `print.text` (a symbol) and `print.value` (any value, such as
a list) are the last box of `main`: they print and give status 0. To print and go on, use `put.number`, `put.text` and `put.value` of
`lib/io.chyp`, and end with `exit.zero`. The program stops
with an error where a number does not fit in 64 bits, where a recursion is too deep for
its 256 MB stack, or after 33,554,432 pairs at the same time. An argument that does not fit has its own message,
`an argument does not fit in 64 bits`. The exit status is 1 for all of them. Lists can
hold programs, and `run` runs them, also those that were made while running, but such a program only prints through `lib.interact`, see below.
Do not edit `build/`.

## Arrays

`import lib.array` has whole arrays of numbers as values: `array.make` (how many, program -> array), `array.at`, `array.size`,
`array.add`, `array.sub`, `array.mul`, `array.times` (number, array), `array.map` (program, array), `array.put`, `array.sum`.
Nothing changes an array; `array.put` gives a new one. An array is also the list of its numbers. For a native program,
import `lib.array_native` instead, which adds `one.array` and `two.arrays` (from the arguments) and `print.array`, and
put `array.stored` where the numbers should be worked out and kept.

## Programs with a state

`import lib.stateful`. Write one step as a program `(state . input) -> (next state . output)`. Then `state.trace` (process, first state,
list of inputs) gives `(last state . list of outputs)`, and `state.program` (process, state) gives a program that keeps the state itself:
`state.run` (program, input) gives its next version and the output. Laws for proofs are in `lib/stateful_laws.chyp`.

To let such a program read and print, `import lib.interact`: its outputs are requests (`to.print`, `to.write`, `to.ask`, `to.read`, `to.line`,
`to.text`, `to.exit`), its next input is the answer, and `def main = no.arguments ; my.program * id ; interact` runs it.
