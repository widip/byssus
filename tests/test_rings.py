"""compiler/rings.chyp: which definitions call each other in a circle."""
from random import Random

from byssus import backend
from byssus.loader import components, rings


def reach(graph):
    out = {n: set(ms) for n, ms in graph.items()}
    for k in graph:
        for n in graph:
            if k in out[n]:
                out[n] |= out[k]
    return out


def test_rings_are_what_reaches_each_other():
    random = Random(0)
    with backend('both'):
        for size in (0, 1, 2, 3, 6, 12, 25):
            for calls in (0.5, 1, 1.5, 3):
                for _ in range(6):
                    names = [f'f{k}' for k in range(size)]
                    random.shuffle(names)
                    graph = {n: set() for n in names}
                    for _ in range(int(size * calls)):
                        graph[random.choice(names)].add(random.choice(names))
                    ring, cyclic = components(graph)
                    far = reach(graph)
                    assert cyclic == {n for n in names if n in far[n]}
                    for a in names:
                        for b in names:
                            assert (ring[a] == ring[b]) == (a == b or (b in far[a] and a in far[b]))


def test_long_chains():
    with backend('both'):
        size = 400
        chain = [(k, [k + 1] if k + 1 < size else []) for k in range(size)]
        assert len(set(rings(chain))) == size
        assert set(rings(chain[:-1] + [(size - 1, [0])])) == {(1, 1)}
