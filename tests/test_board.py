"""`byssus moves --page`: the same moves, chosen in a browser."""
import json
import shutil
import threading
import urllib.error
import urllib.request

import pytest

from byssus.board import everything, server_for
from byssus.loader import check_proofs, load
from byssus.specialize import PRELUDE

TEXT = '# mine\nimport lib.laws\nimport lib.loops\n\ndef double = copy ; add\n\nrewrite double_add :\n  add ; double\n\ndef after = double\n'
GOAL = 'double * double ; add'


@pytest.fixture
def path(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'twice.chyp').write_text(TEXT)
    return str(tmp_path / 'twice.chyp')


@pytest.fixture
def ask(path):
    server = server_for(path, 'double_add', GOAL)
    threading.Thread(target=server.serve_forever, daemon=True).start()

    def send(where='state', what=None, key=server.key, host=None):
        r = urllib.request.Request(f'http://127.0.0.1:{server.server_port}/{where}?key={key}',
                                   json.dumps(what).encode() if what else None, {'Host': host} if host else {})
        with urllib.request.build_opener(urllib.request.ProxyHandler({})).open(r) as f:
            return f.read().decode()
    yield send
    server.shutdown()
    server.server_close()


def test_steps_go_to_the_file_and_back(path, ask):
    s = json.loads(ask())
    for rule in ('double_def', 'copy_add'):
        s = json.loads(ask('act', {'rule': rule, 'term': next(m['term'] for m in s['moves'] if m['rule'] == rule)}))
    assert s['steps'] == 2 and not s['finished']
    prog = load(path)
    assert not prog.errors and 'after' in prog.defs and all(r.ok for r in check_proofs(prog.state))
    assert 'no longer fits' in json.loads(ask('act', {'rule': 'copy_add', 'term': 'add'}))['problem']
    ask('act', {'undo': 1})
    assert json.loads(ask('act', {'undo': 1}))['steps'] == 0
    with open(path) as f:
        assert f.read() == TEXT
    assert 'has no steps' in json.loads(ask('act', {'undo': 1}))['problem']


def test_the_page_says_what_kind_of_law_is_missing(path, ask):
    now = json.loads(ask())
    assert now['left'].startswith('Another drawing') and not any(m['same'] for m in now['moves'])
    made = everything(path, 'double_add', GOAL)
    last = next(d for d in made['diagrams'] if any(m['done'] for m in d['moves']))
    assert last['left'].startswith('The same drawing') and any(m['same'] for m in last['moves'])


def test_other_pages_can_not_write(path, ask):
    for wrong in ({'key': 'x'}, {'key': ''}, {'host': 'evil.example'}):
        with pytest.raises(urllib.error.HTTPError, match='403'):
            ask('act', {'undo': 1}, **wrong)
    assert '<h1 id="title">' in ask('')


def test_everything_that_the_rules_reach(path):
    d = everything(path, 'double_add', GOAL)
    assert len(d['diagrams']) == 152
    far, now = {0: 0}, [0]
    while now:                                                   # the shortest proof
        now = [m['to'] for i in now for m in d['diagrams'][i]['moves'] if m['to'] not in far and not far.update({m['to']: far[i] + 1})]
    assert [far[i] for i, x in enumerate(d['diagrams']) if x['finished']] == [9]
