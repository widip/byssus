"""Which theories have endlessly many things in every world? For these tools/small_worlds.py looks in vain, unless what is given below is of another kind than what it is made from.

    PYTHONPATH=FOLDER_OF_CHYP python tools/endless.py TWEE SECONDS [THEORY...]

It tries the reasons below. Each is one or more questions for Twee (see tools/collapse_relations.py), and if all follow from the laws of a theory, a world with more than one thing has
endlessly many. That a theory isn't named here says nothing. The reasons are of three forms:

    pair      two things make a thing, and it gives both back. With n things there are n * n pairs, so n is 0, 1 or endless
    next      a box gives different things for different things, and some thing is never given. A box like that on n things would give all n
    halves    the things are a group where each can be halved, so doubling gives all things, and no thing but 0 is its own opposite: their number is odd. And they are a group
              where x + x = 0, so their number is even, or there is one thing"""
import collections
import os
import re
import sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collapse_relations import ask, name, near, problem, theories


def pair(box): return f'pair: {box}', [f'![A,B,C,D]: (({name(box, "f")}(A,B)={name(box, "f")}(C,D)) => (A=C & B=D))']


STONE = 'f_sum_2e_of(f_stone(R))'
REASONS = dict([pair(box) for box in ('pair', 'cons', 'two', 't_pair', 'by')] + [
    # what the constant map to x is, for x. It is never the map that does nothing, if there are two things
    ('next: constant', ['![S,A,B]: ((f_constant(S,A)=f_constant(S,B)) => (A=B))', '![S,A,X,Y]: ((f_constant(S,A)=f_unit(f_chaining(S))) => (X=Y))']),
    # c times x, for a c that isn't 1. It is never 1
    ('next: product', ['![A,B,C]: ((f_product(A,C)=f_product(B,C)) => (A=B))', '![A,C]: ((f_product(A,C)=f_one) => (C=f_one))']),
    # the relation x after left, the first part of a pair. It is never the relation "the same"
    ('next: left', ['![A,B]: ((f_then(f_left,A)=f_then(f_left,B)) => (A=B))', '![A,X,Y]: ((f_then(f_left,A)=f_same) => (X=Y))']),
    ('halves', ['![X,Y,Z]: (f_add(f_add(X,Y),Z)=f_add(X,f_add(Y,Z)))', '![X]: (f_add(X,f_zero)=X)', '![X]: (f_add(X,f_neg(X))=f_zero)', '![X]: (f_add(f_halve(X),f_halve(X))=X)',
                *(f'![R,X,Y,Z]: ({e})' for e in (f'f_with({STONE},f_with({STONE},X,Y),Z)=f_with({STONE},X,f_with({STONE},Y,Z))', f'f_with({STONE},X,f_unit({STONE}))=X',
                                                 f'f_with({STONE},X,X)=f_unit({STONE})'))]),
])


KNOWN = collections.defaultdict(list)


def why(twee, seconds, theory):
    """the first reason that holds, and the laws that Twee used"""
    laws = problem(theory)[0]
    boxes = set(re.findall(r'\bf_\w+\(?', ' '.join(laws.values())))
    for reason, questions in REASONS.items():
        if not set(re.findall(r'\bf_\w+\(?', ' '.join(questions))) <= boxes: continue
        used = set()
        for q in questions:
            # laws that were enough in another theory are enough here
            some = next((k for k in KNOWN[q] if k.items() <= laws.items()), None)
            for steps in (2, 3, 4, None) if some is None else ():
                yes, these = ask(twee, max(1, seconds // 4) if steps else seconds, near(q, laws, steps) if steps else laws, q)
                if yes:
                    some = {law: laws[law] for law in these}
                    KNOWN[q].append(some)
                    break
            if some is None: break
            used |= set(some)
        else: return reason, sorted(used)
    return None


if __name__ == '__main__':
    twee, seconds, *some = sys.argv[1:]
    some = [t.replace('.', '/') for t in some] or theories()
    with ThreadPoolExecutor(4) as pool:
        for theory, r in zip(some, pool.map(lambda t: why(twee, int(seconds), t), some)):
            print(f'{theory}: ' + (f'{r[0]}, by {", ".join(r[1])}' if r else 'no reason found'), flush=True)
