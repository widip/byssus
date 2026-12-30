"""What was added to compiler/users.chyp for emit.py, native.py and select.py."""
from random import Random

from byssus import backend
from byssus.needed import alive
from byssus.x86.users import CHECK, WRITES, counts, how_often, reached, waiting


def steps(random):
    """Steps that each make up to two values, from values that are there already."""
    out, n = [], 3
    for _ in range(random.randint(0, 12)):
        made = list(range(n, n + random.randint(0, 2)))
        out.append((made, random.choices(range(n), k=random.randint(0, 3))))
        n += len(made)
    return out, n


def test_how_often():
    random = Random(0)
    with backend('both'):
        assert counts([2, 0, 7], [0, 2, 2, 1, 2]) == [3, 1, 0]
        assert how_often('banana') == {'b': 1, 'a': 3, 'n': 2} and how_often([]) == {}
        for _ in range(100):
            uses = random.choices(range(12), k=random.randint(0, 30))
            assert sum(counts(list(range(12)), uses)) == len(uses)


def test_what_is_needed():
    random = Random(1)
    with backend('both'):
        assert alive([([1], ([0], 0)), ([2], ([0], 0)), ([3], ([1], 0)), ([4], ([2], 1))], [3]) == [1, 1, 1, 1]
        for _ in range(150):
            todo, n = steps(random)
            end = random.sample(range(n), random.randint(0, min(n, 2)))
            stays = [int(random.random() < .1) for _ in todo]
            start = [*end, *(u for (_, used), s in zip(todo, stays) if s for u in used)]
            far = set(reached(start, [(m, used) for made, used in todo for m in made]))
            # each value is made once, so what is needed is what the end, or a step that stays, can be traced back to
            assert alive([(made, (used, s)) for (made, used), s in zip(todo, stays)], end) == [
                int(s or bool(far & set(made))) for (made, _), s in zip(todo, stays)]


def test_what_waits_for_a_check():
    random = Random(2)
    with backend('both'):
        assert waiting([([1], ([0], WRITES)), ([2], ([0], CHECK)), ([3], ([2], 0)), ([4], ([3], WRITES))]) == 1
        for _ in range(150):
            todo, _ = steps(random)
            kinds = [random.choice([0, 0, CHECK, WRITES]) for _ in todo]
            made_by = {m: i for i, (made, _) in enumerate(todo) for m in made}

            def late(i):
                return kinds[i] == CHECK or any(late(made_by[u]) for u in todo[i][1] if u in made_by)
            assert waiting([(made, (used, k)) for (made, used), k in zip(todo, kinds)]) == sum(
                k == WRITES and late(i) for i, k in enumerate(kinds))
