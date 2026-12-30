# What we didn't write

byssus is a project of WIDIP LLC: Copyright 2026 WIDIP LLC, [Apache License 2.0 with LLVM Exceptions](LICENSE). The parts below belong to their authors and keep their own licences.

## Included

| Where | From | Licence |
|---|---|---|
| `byssus/kernel/` | [Chyp](https://github.com/akissinger/chyp), commit 3d28483, Copyright (C) 2022-2023 Aleks Kissinger. With changes: each changed file says so at the top, and [the list](byssus/kernel/README.md) says what | Apache 2.0, [text](byssus/kernel/LICENSE) |
| a few lines of `byssus/loader.py` that repeat methods of Chyp's `state.py`, to extend them | the same | Apache 2.0 |
| `examples/rapidhash/rapidhash.h`, and the `.s` files beside it, which gcc and clang made from it | [rapidhash](https://github.com/Nicoshev/rapidhash), Copyright (C) 2025 Nicolas De Carli, based on wyhash by Wang Yi | MIT, text in the file |

The Python package contains the first two, and not the third. Programs that you compile contain nothing of the three.

## Only in the download `byssus-proofs`

| Where | From | Licence |
|---|---|---|
| the numbers of `products/matrices/complex48` | AlphaEvolve's product, from [alphaevolve_results](https://github.com/google-deepmind/alphaevolve_results), Copyright 2025 Google LLC. Changed: `products/README.md` says how | Apache 2.0 and [CC-BY 4.0](https://creativecommons.org/licenses/by/4.0/) |
| the numbers of `products/matrices/rational48` | [PLinOpt](https://github.com/jgdumas/plinopt), by Jean-Guillaume Dumas, Bruno Grenet, Clément Pernet and Alexandre Sedoglavic. Not changed | CeCILL-B, text in `products/sources/` |

## Used, and not included

| What | For | Licence |
|---|---|---|
| [lark](https://github.com/lark-parser/lark), by Erez Shinan and others | reads `.chyp` files. pip installs it with byssus: the only dependency | MIT |
| [Python](https://www.python.org) | runs byssus | PSF |
| `as` and `ld`, of [GNU binutils](https://www.gnu.org/software/binutils/) | native programs. Start as separate programs | GPL 3 |
| [z3](https://github.com/Z3Prover/z3), [pytest](https://pytest.org), [gcc](https://gcc.gnu.org), [clang](https://clang.llvm.org), [QEMU](https://www.qemu.org) | tests, and `byssus boot` for QEMU | MIT, MIT, GPL 3, Apache 2.0 with LLVM exceptions, GPL 2 |
| Arimo, IBM Plex Mono and Noto Serif, from [Google Fonts](https://fonts.google.com) | the project page loads them | Open Font License |
| [Twee](https://github.com/nick8325/twee), by Nick Smallbone | found most proofs in `theorems/` | see there |

The ideas come from many places, and each file names its own. The main one is
[Programs as Diagrams](https://arxiv.org/abs/2208.03817), by Dusko Pavlovic. Ideas are not copied text, so there is no licence to keep, only a debt.
