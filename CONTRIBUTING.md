# Contributing

    pip install -e '.[laws,test]'
    python -m pytest -n 4                # 10 to 20 minutes
    python docs/build.py                 # the site and the pictures, half a minute

- A rule has to be true for every number, not only for those of 64 bits. If z3 can state it, add its file to `tests/test_z3_laws.py`.
- `.chyp` files use the grammar of Chyp, without additions, so that Chyp can check them too.
- Say what is proved and what is only tested.
- The most useful report is a proof of something false that `byssus check` accepts without a note.
