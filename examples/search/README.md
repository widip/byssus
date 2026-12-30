# A file searcher

It walks through folders, follows .gitignore, and prints the lines that match a regular expression. All of it is Chyp.

    byssus run examples/search -n 'fn\s+[a-z_]+\(' src

The first time, byssus compiles the searcher, in about a minute. `byssus compile examples/search/search.chyp` writes the program to `examples/search/build/search`,
which starts without Python; the times below are of that program.

Options: `-n -N -i -s -c -l -F -. -u -H -I -j N -e PATTERN --`. Status 0: a line matched, 1: none, 2: something was wrong.

- Tested, not proved: 62 searches of the Linux 6.6 sources give the lines and the status of ripgrep 14.1.0 with `--no-unicode`. In 1,500
  random folders with random .gitignore files, 10 gave something else.
- On those sources the compiled searcher, `build/search`, was faster than ripgrep 14.1.0 in all 6 searches we timed, on three Intel Xeon cloud machines: 42 to 69% of its time
  with one core, 42 to 73% with four. In one 84 MB file with one core it was faster in all 13 searches, at 13 to 93%.
- ASCII only for `\w`, `\d`, `\s` and `-i`. No `\b`, `-w`, long options, colours or context lines. At most 63 places for a character in
  an expression. .gitignore files above the folder are not read.
- It uses AVX2 where the processor has it.
