"""Executable exact-rational construction and decoding for the manuscript.

Taxa 0,1,2,3 are a,b,c,z; source vertex v is taxon v+4.
Ports are None (bottom) or (side,index), and a code maps taxa to port lists.
No external Python packages are required.
"""
from fractions import Fraction
from itertools import permutations


ANCHORS = ((0,1,3), (0,3,2), (1,3,0), (2,3,1))


def port_triplet(p, q, r):
    if p == q:
        return p != r
    if p == r or q == r:
        return False
    if p is None:
        return q[0] != r[0] or r[1] < q[1]
    if q is None:
        return p[0] != r[0] or r[1] < p[1]
    if r is None:
        return p[0] == q[0]
    return p[0] == q[0] and (r[0] != p[0] or r[1] < min(p[1], q[1]))


def displays(code, x, y, z):
    for p, q, r in zip(code[x], code[y], code[z]):
        if not p == q == r:
            return port_triplet(p, q, r)
    return False


def guards(code, v):
    return int(displays(code,v+4,1,0)) + int(displays(code,1,3,v+4))


def total(weights):
    return sum((sum(row, Fraction(0)) for row in weights), Fraction(0))


def order_score(weights, ranks):
    return sum((w for u,row in enumerate(weights) for v,w in enumerate(row)
                if ranks[u] < ranks[v]), Fraction(0))


def network_score(weights, code):
    n = len(weights)
    count = sum(displays(code,*t) for t in ANCHORS)
    g = [guards(code,v) for v in range(n)]
    return total(weights)*count + sum(
        (w*(g[u]+g[v]+int(displays(code,3,v+4,u+4)))
         for u,row in enumerate(weights) for v,w in enumerate(row)), Fraction(0))


def triplet_instance(weights):
    """Return weighted observations; zero weights are omitted."""
    n = len(weights)
    assert all(len(row) == n for row in weights)
    assert all(w >= 0 for row in weights for w in row)
    assert all(weights[v][v] == 0 for v in range(n))
    mass = total(weights)
    out = [(t,mass) for t in ANCHORS if mass]
    for v in range(n):
        degree = sum((weights[u][v]+weights[v][u] for u in range(n)), Fraction(0))
        if degree:
            out.extend((((v+4,1,0),degree), ((1,3,v+4),degree)))
    out.extend(((3,v+4,u+4),w) for u,row in enumerate(weights)
               for v,w in enumerate(row) if w)
    return out


def canonical(ranks):
    top = max(ranks,default=0)+2
    code = {0:((False,0),(False,0)), 1:((False,top),(False,0)),
            2:((True,0),(False,0)), 3:(None,(False,0))}
    code.update({v+4:((False,r+1),(False,v+1)) for v,r in enumerate(ranks)})
    return code


def refine(ranks):
    n = len(ranks)
    return [(n+1)*r+v for v,r in enumerate(ranks)]


def decode(code, n):
    """The manuscript's polynomial repair, including injective tie refinement."""
    if not all(displays(code,*t) for t in ANCHORS):
        return list(range(n))
    for d,ports in enumerate(zip(*(code[x] for x in range(4)))):
        if len(set(ports)) > 1:
            ranks = [0 if code[v+4][d] is None else code[v+4][d][1] for v in range(n)]
            return refine(ranks)
    raise AssertionError('displayed scaffold has no separating coordinate')


def optimum(weights):
    n = len(weights)
    best = Fraction(0)
    for order in permutations(range(n)):
        ranks = [0]*n
        for i,v in enumerate(order):
            ranks[v] = i
        best = max(best,order_score(weights,ranks))
    return best


def half_order(weights):
    n = len(weights)
    forward,reverse = list(range(n)),list(reversed(range(n)))
    return max((forward,reverse),key=lambda r:order_score(weights,r))
