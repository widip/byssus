The proof checker of [Chyp](https://github.com/akissinger/chyp) by Aleks Kissinger,
Apache License 2.0 (see LICENSE), from commit 3d2848361e261b07a86daaacf70b2b4b018affcf.
The graphical editor and the layout code are left out.

Changes:

- `term.py` imports `graph` relatively.
- `graph.py` copies graphs field by field instead of with `copy.deepcopy`, for speed,
  and `insert_id_after` leaves the outputs alone when the vertex is not one. `merge_vertices` and
  `remove_vertex` only write the inputs and outputs again when the vertex is one of them.
- `matcher.py` compares the boxes of two graphs before it looks for an isomorphism, for speed.
- `state.py` asks a new method, `module_path`, where an imported file is, so that `loader.py` can also look elsewhere.

`byssus/loader.py` extends the parser state without changing it here: a repeated
import of one file does nothing. Chyp reads it again and reports each of its rules and
definitions as "already defined", but keeps the first one, so every proof step is judged the same.

`parser.py` is unchanged. `import x as a` gives names that start with a dot, such as `.a.thing`, which
nothing can refer to, so use plain imports.

What stands after `by` must be a `rule`, a `rewrite` or a definition, as in Chyp. A `theorem`
there is an error.
