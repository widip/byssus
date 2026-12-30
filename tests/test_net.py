"""The network, net.chyp, on this computer only: a program that connects, and the web server examples/native/serve.chyp."""
import http.client
import os
import shutil
import socket
import subprocess
import threading
from pathlib import Path

import pytest

from byssus.cli import main
from byssus.specialize import PRELUDE
from test_native import needs_tools

HERE = Path(__file__).parent
pytestmark = needs_tools


@pytest.fixture(scope='module')
def programs(tmp_path_factory):
    folder = tmp_path_factory.mktemp('net')
    shutil.copytree(PRELUDE, folder / 'lib')
    shutil.copy(HERE / 'net_boxes.chyp', folder)
    shutil.copy(HERE.parent / 'examples' / 'native' / 'serve.chyp', folder)
    for name in ('net_boxes', 'serve'):
        assert main(['compile', str(folder / (name + '.chyp'))]) == 0
    return folder / 'build'


def free_port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        return s.getsockname()[1]


def test_connect(programs):
    data = os.urandom(300_000)
    with socket.create_server(('127.0.0.1', 0)) as server:
        port, got = server.getsockname()[1], []

        def answer():
            for _ in range(2):
                c, _ = server.accept()
                with c:
                    got.append(c.recv(100))
                    c.sendall(data)
        t = threading.Thread(target=answer, daemon=True)
        t.start()
        for where in ('127.0.0.1', 'localhost'):
            out = subprocess.run([programs / 'net_boxes', where, str(port), 'some text'], capture_output=True, timeout=20)
            assert out.returncode == 0 and out.stdout == data
        t.join(10)
    assert got == [b'some text'] * 2


@pytest.mark.parametrize('where', ['127.0.0.1', '127.0.0.256', 'no.such.host.invalid'])
def test_nobody_there(programs, where):
    out = subprocess.run([programs / 'net_boxes', where, str(free_port()), 'x'], capture_output=True, timeout=20)
    assert out.returncode == 1 and out.stderr == (b'-111' if where == '127.0.0.1' else b'-2')


def test_serve(programs, tmp_path):
    folder, port = tmp_path / 'www', free_port()
    folder.mkdir()
    (folder / 'index.html').write_text('<h1>ñ</h1>')
    (folder / 'big').write_bytes(big := os.urandom(500_000))
    (tmp_path / 'secret').write_text('secret')
    server = subprocess.Popen([programs / 'serve', str(port)], cwd=folder, stdout=subprocess.PIPE)
    try:
        assert server.stdout.readline() == b'ready\n'

        def get(path):
            c = http.client.HTTPConnection('127.0.0.1', port, timeout=20)
            c.putrequest('GET', path, skip_host=True)
            c.endheaders()
            r = c.getresponse()
            return r.status, r.read()
        assert get('/') == (200, '<h1>ñ</h1>'.encode())
        assert get('/big') == (200, big)
        for path in ('/nope', '/../secret', '/' + str(tmp_path / 'secret'), '/.', '//etc/passwd'):
            assert get(path)[0] == 404, path
        with socket.create_connection(('127.0.0.1', port)) as s:       # someone who says nothing, and someone who leaves in the middle
            pass
        with socket.create_connection(('127.0.0.1', port)) as s:
            s.sendall(b'GET /big HTTP/1.0\r\n\r\n')
            s.recv(10)
        assert get('/')[0] == 200
        again = subprocess.run([programs / 'serve', str(port)], capture_output=True, timeout=20)
        assert again.returncode == 1 and again.stderr == b'this port can not be used\n'
        with socket.socket() as s:                                    # it is only there for this computer
            assert s.connect_ex(('127.0.0.2', port)) != 0
    finally:
        server.kill()
        server.wait()
