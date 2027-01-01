# From Python to Chyp

`translate.py` turns a file in a small part of Python into Chyp definitions, and a Chyp definition into Python.

    python examples/from-python/translate.py examples/from-python/examples/table.py > examples/from-python/table.chyp
    byssus run examples/from-python/table.chyp

    python examples/from-python/translate.py FILE.py            Python -> Chyp
    python examples/from-python/translate.py FILE.chyp NAME     Chyp -> Python, one definition and all that it uses

It needs byssus installed. The Chyp file has to be in a folder with a `lib/`, as every folder here (`byssus new` makes one).

## What it translates

Functions with whole numbers, pairs, `if`, `while`, `for ... in range(...)`, `break`, early `return` and `print`.
[`examples/table.py`](examples/table.py) has all of it in one file.

| In Python | In Chyp |
|---|---|
| a name used many times, or never | `copy`, `del` and `sw` |
| `if`, and a `return` before the end | two definitions, and `ite` picks the one that runs |
| `while`, `for`, `break` | a definition that calls itself |
| `print(...)`, with `sep` and `end` | one more input and output, the world, in every function that prints or calls one that does |
| a function that prints and gives a value | gives `(value . world)`. Without a value it gives the world alone |
| code outside functions, or `main()` at the end | `def main`, with exit status 0 |
| `def main(argc, argv)` that prints, or `def main(argc, argv, world)` | `def main` itself, and its value is the exit status |
| a name that the library or Chyp itself has, such as `failed` or `copy` | `py.failed`. A comment at the top says so |

## What it refuses

Everything else: floats, dicts, lists, objects, exceptions, closures, modules, texts that are not printed, `continue`, f-strings, type hints and more.
It names each line and the reason, and translates nothing:

    bad.py:2: `1.5`: Chyp has whole numbers only, no floats
    bad.py:3: `x`: `for` goes through a range only

A name that gets its first value inside a loop has none after it, unless the loop is a `while True` that sets it before every `break`. Python finds out
while it runs; here the file is refused.

## Tested, not proved

**That a translation does what Python does is tested, not proved**: there is no model of Python in Chyp. `tests/test_translate.py` compares both
on made-up programs, in byssus's interpreter and compiled. They are not the same in two ways:

- where Python stops with an error, Chyp goes on: dividing by 0 gives 0. The tests leave such programs out;
- numbers in Python have no limit. A compiled program stops when one does not fit in 64 bits, and the interpreter prints such a number wrong.

## What is proved

Section 8.3.3 of [Programs as Diagrams](https://arxiv.org/abs/2208.03817) says that any two programming languages are isomorphic.
`isomorphism.chyp` builds that for Chyp and small Python: `kappa` turns a Chyp program into a Python program, and `chi` turns it back. `isomorphism_proof.chyp`
proves four equations in 498 steps. Chyp accepts every step. **`byssus check` refuses the file**: it uses `run_ite` and erases programs, such as `spell`, that `check` can't see end.
That they end is assumed here, and the laws of the library are only safe where nothing that may not end is erased. So count these four as proved only if those programs end:

    chi_kappa   py.closed ; kappa ; chi = py.closed          there and back, from Chyp
    kappa_chi   py.text ; chi ; kappa = py.text              there and back, from Python
    run_kappa   a Chyp program and its translation give the same answers
    run_chi     a Python program and its translation give the same answers

- It rests on the 46 rules of `isomorphism_laws.chyp`, which are **tested, not proved**. The most important ones are about the translator: that a
  translation keeps the program that it was made from, that a Chyp program and its Python give the same answer, and that the translator ends. It also rests on 20 rules of byssus's library, such as those about pairs.
- What a Python program means there is *defined* by its translation to Chyp. So the proof says nothing about Python itself.
- `chi` covers small Python, with `for` and `break`. `print`, new names and refusals are outside the proof: `front.py` does them, before and after the translator.
  A text that is not small Python, such as one with `print`, counts there as a program that answers 0.

## The files

| | |
|---|---|
| `translate.py` | the command |
| `front.py` | refusals with line and reason, `print`, names that clash |
| `python/` | the translator, in the small Python that it translates |
| `values`, `to_python`, `to_chyp.chyp` | the translator in Chyp, made by itself. The Python is above each definition |
| `isomorphism.chyp`, `_laws`, `_proof` | `kappa` and `chi`, what they rest on, and the proof |
| `close.py` | makes a Chyp definition stand alone, with the supercompiler |
| `make.py` | makes the files again after a change in `python/` |
