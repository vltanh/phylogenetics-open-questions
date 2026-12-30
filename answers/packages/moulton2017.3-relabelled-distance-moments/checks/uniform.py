"""Uniform labelled binary level-one networks with disjoint cycles and bifurcating root."""
from fractions import Fraction
from functools import cache
from math import factorial, prod
from itertools import count, product
import argparse
import json

import local_moments as lm
import rf_moments as rf


@cache
def chains(n):
    if n == 0:
        return ((),)
    return tuple((a,) + b for i in range(1, n + 1)
                 for a in shapes(i) for b in chains(n-i))


@cache
def shapes(n):
    if n == 1:
        return ((),)
    out = []
    for k in range(1, n):
        for x, y in product(shapes(k), shapes(n-k)):
            if x <= y:
                out.append((0, x, y))
        for i in range(n-k+1):
            for left, right in product(chains(i), chains(n-k-i)):
                if left <= right:
                    out.extend((1, left, right, z) for z in shapes(k))
    return tuple(out)


@cache
def automorphisms(t):
    if not t:
        return 1
    flip = 1 + int(t[1] == t[2])
    children = t[1:] if t[0] == 0 else t[1] + t[2] + (t[3],)
    return flip * prod(map(automorphisms, children))


def graph(t):
    edges, leaves = [], {}
    ids = count()

    def vertex(parent=None):
        v = 'v' + str(next(ids))
        if parent is not None:
            edges.append((parent, v))
        return v

    def visit(shape, parent=None):
        top = vertex(parent)
        if not shape:
            leaves[top] = str(len(leaves))
        elif shape[0] == 0:
            for child in shape[1:]:
                visit(child, top)
        else:
            bottom = vertex()
            for side in shape[1:3]:
                u = top
                for child in side:
                    u = vertex(u)
                    visit(child, u)
                edges.append((u, bottom))
            visit(shape[3], bottom)
    visit(t)
    return dict(edges=edges, leaves=leaves)


def uniform(n):
    if n < 2:
        raise ValueError("At least two labels required")
    taxa = list(map(str, range(n)))
    items = []
    for t in shapes(n):
        g = graph(t)
        size, rem = divmod(factorial(n), automorphisms(t))
        assert rem == 0
        items.append((size, rf.prepare(n, rf.graph_clusters(taxa, g)),
                      *(lm.profile(taxa, g, r) for r in (2, 3, 'both'))))
    total = sum(x[0] for x in items)
    mean = [Fraction()] * 4
    raw = [Fraction()] * 4
    for a, b in product(items, repeat=2):
        mass = Fraction(a[0]*b[0], total**2)
        d = rf.moments(a[1], b[1])
        pair = [(d["mean"], d["variance"])]
        pair.extend(lm.moments(n, r, a[i], b[i]) for i, r in enumerate((2, 3, 'both'), 2))
        for i, (m, v) in enumerate(pair):
            mean[i] += mass * m
            raw[i] += mass * (v + m*m)
    return total, {key: (m, q - m*m) for key, m, q in
                   zip(("rf", "binet", "trinet", "both"), mean, raw)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    total, values = uniform(parser.parse_args().n)
    print(json.dumps(dict(labelled=total, moments=values), default=str))
