"""Everything that is about x86-64. What the instructions do is in Chyp, in prelude/x86/.

From assembly to a diagram:     registers, syntax, decode, draw
Rewriting that diagram:         optimize, with memory, choices, ranges, paths and overlap for the rules of those names; discover
From a diagram to assembly:     emit
From a Chyp program to one:     native, select, write, program
Commands:                       assembly (optimize, equal), execute (execute), build (compile)
"""
