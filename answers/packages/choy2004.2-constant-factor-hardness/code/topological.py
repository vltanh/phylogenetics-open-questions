"""A tree and a routing network for bounded three-dimensional matching."""

from collections import Counter
from itertools import product

from networks import Graph


def bounded(q, triples):
    return q >= 1 and all(len(e) == 3 and all(v in range(q) for v in e)
                          for e in triples) and all(
        max(Counter(e[c] for e in triples).values(), default=0) <= 3 for c in range(3))


def matching(triples):
    return all(len({e[c] for e in triples}) == len(triples) for c in range(3))


def offset(q, triples):
    family = {(i, q+i) for i in range(q)} | {(q+i, i) for i in range(q)}
    for x, _, z in triples:
        family.update(((x, z), (q+z, q+x)))
    return 6*(2*q+1) + 2*q + len(family) + len(triples)


def routing(q, triples, short=False):
    triples = sorted(set(triples))
    if not bounded(q, triples):
        raise ValueError("Expected a nonempty part size and degree at most three")
    k = q+1
    baseline = 11*k if short else offset(q, triples)
    tail = [("guard", a) for a in range(baseline-2*k)]
    labels = {("coord", c, i, j) for c, i, j in product(range(3), range(k), range(3))}
    occurrence = {}
    count = Counter()
    for e in triples:
        group = []
        for c, v in enumerate(e):
            group.append(("coord", c, v, count[c, v]))
            count[c, v] += 1
        occurrence[e] = group

    def reserve(i):
        return [("local", i, b) for b in range(2)]

    left = Graph()
    groups = [*occurrence.values(), *(reserve(i) for i in range(k))]
    spare = sorted(labels - {a for e in triples for a in occurrence[e]})
    left.root = left.comb([left.comb([left.leaf(a) for a in g]) for g in groups]
                          + [left.leaf(a) for a in spare + tail])

    right = Graph()
    for c, j in product(range(3), range(k)):
        dest = right.comb([right.leaf(("coord", c, j, a)) for a in range(3)])
        for i in range(k):
            next_row = ("row", i, c, j+1) if j+1 < k else ("column", c, i, 0)
            next_col = ("column", c, j, i+1) if i+1 < k else dest
            right.arc(("row", i, c, j), ("column", c, j, i))
            right.arc(("row", i, c, j), next_row)
            right.arc(("column", c, j, i), next_col)
    slots = []
    for i in range(k):
        pair = right.comb([right.leaf(a) for a in reserve(i)])
        axes = right.comb([("row", i, c, 0) for c in range(3)])
        slots.append(right.comb([pair, axes]))
    right.root = right.comb(slots + [right.leaf(a) for a in tail])
    left.validate(tree=True)
    right.validate()
    assert set(left.labels.values()) == set(right.labels.values())
    assert len(left.children) + len(right.children) == 6*k*k + 44*k + 4*(len(tail)-2) + 6

    def route(selected):
        selected = set(selected)
        if not (selected <= occurrence.keys() and matching(selected)):
            raise ValueError("The requested family must be a matching in the input")
        choices = {}
        keep = set(tail)
        for i, e in enumerate(sorted(selected)):
            keep.update(occurrence[e])
            for c, j in enumerate(e):
                choices["column", c, j, i] = ("row", i, c, j)
                for r in range(i+1, k):
                    choices["column", c, j, r] = ("column", c, j, r-1)
        for i in range(len(selected), k):
            keep.update(reserve(i))
        return keep, choices

    return left, right, route
