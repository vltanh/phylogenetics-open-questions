#!/usr/bin/env python3
"""Independent rooted-tree and Kingman-event enumeration (standard library only).

The Lean proofs are authoritative. This program independently regenerates the 15
tree topologies, their 225 reconciliation costs, and exact rational witnesses.
It also exposes infer_counts(counts), a fixed-size integer quartet estimator.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
import json


def node(x, y):
    return tuple(sorted((x, y), key=str))


@cache
def taxa(t):
    return frozenset((t,)) if isinstance(t, int) else taxa(t[0]) | taxa(t[1])


@cache
def topologies(labels):
    if len(labels) == 1:
        return (labels[0],)
    result = []
    for n in range(1, len(labels)):
        for left in combinations(labels, n):
            if labels[0] not in left:
                continue
            right = tuple(x for x in labels if x not in left)
            result.extend(node(a, b) for a in topologies(left) for b in topologies(right))
    return tuple(result)


def clades(t):
    return [] if isinstance(t, int) else [taxa(t)] + clades(t[0]) + clades(t[1])


def cover(g, cluster):
    if taxa(g) <= cluster:
        return 1
    return 0 if isinstance(g, int) else cover(g[0], cluster) + cover(g[1], cluster)


def dc(g, s):
    return sum(cover(g, cluster) - 1 for cluster in clades(s)[1:])


def balanced(t):
    return isinstance(t[0], tuple) and isinstance(t[1], tuple)


@cache
def root_law(state):
    if len(state) == 1:
        return {state[0]: Q(1)}
    out = defaultdict(Q)
    pairs = tuple(combinations(range(len(state)), 2))
    for i, j in pairs:
        nxt = tuple(sorted([t for k, t in enumerate(state) if k not in (i, j)]
                           + [node(state[i], state[j])], key=str))
        for g, p in root_law(nxt).items():
            out[g] += p / len(pairs)
    return dict(out)


def caterpillar_law(x, y):
    out = defaultdict(Q)

    def add(state, mass):
        for g, p in root_law(tuple(sorted(state, key=str))).items():
            out[g] += mass * p

    add([node(node(0, 1), 2), 3], (1-x)*(1-y))
    add([node(0, 1), 2, 3], (1-x)*y)
    add([0, 1, 2, 3], x*y**3)
    for i, j in combinations(range(3), 2):
        k = 3-i-j
        add([node(i, j), k, 3], x*(y-y**3)/2)
        add([node(node(i, j), k), 3], x*(2-3*y+y**3)/6)
    assert sum(out.values()) == 1 and min(out.values()) >= 0
    return dict(out)


def balanced_law(x, y):
    out = defaultdict(Q)
    for u, p in [([node(0, 1)], 1-x), ([0, 1], x)]:
        for v, q in [([node(2, 3)], 1-y), ([2, 3], y)]:
            for g, r in root_law(tuple(sorted(u+v, key=str))).items():
                out[g] += p*q*r
    assert sum(out.values()) == 1 and min(out.values()) >= 0
    return dict(out)


TREES = topologies((0, 1, 2, 3))
C = node(node(node(0, 1), 2), 3)
B = node(node(0, 1), node(2, 3))


def expected(law, s, a=Q(1), b=Q(1), correction=False):
    return sum(p * (b if balanced(g) else a) * dc(g, s)
               * ((5 if balanced(s) else 4) if correction else 1)
               for g, p in law.items())


def infer_counts(counts):
    """Return all minimizers and 15 integer scores for counts in TREES order.

    With empirical ties, every minimizer is returned. No unproved tie-breaking
    claim or finite-data error guarantee is imposed.
    """
    if len(counts) != 15 or any(type(n) is not int or n < 0 for n in counts):
        raise ValueError("Expected 15 nonnegative integer gene-topology counts")
    scores = [sum(n * (3 if balanced(g) else 2)
                  * (5 if balanced(s) else 4) * dc(g, s)
                  for g, n in zip(TREES, counts)) for s in TREES]
    best = min(scores)
    return [i for i, value in enumerate(scores) if value == best], scores


def verify():
    assert len(set(TREES)) == 15
    assert sum(map(balanced, TREES)) == 3
    for g in TREES:
        assert max(dc(g, s) for s in TREES) == (2 if balanced(g) else 3)
    for s in TREES:
        assert sum(dc(g, s) for g in TREES) == (24 if balanced(s) else 30)
    witnesses = []
    for x, y in [(Q(4, 5), Q(4, 5)), (Q(9, 10), Q(9, 10)), (Q(2, 5), Q(3, 7))]:
        law = caterpillar_law(x, y)
        for a, b in [(Q(1), Q(1)), (Q(1, 3), Q(1, 2)), (Q(7, 3), Q(5, 11))]:
            phi = a*(5*x*y**3+6*x*y+12*y-18)+b*(-x*y**3-3*x*y+6*y)
            assert expected(law, C, a, b)-expected(law, B, a, b) == phi/18
            for s in TREES:
                if s not in (C, B):
                    best_shape = B if balanced(s) else C
                    assert expected(law, s, a, b) > expected(law, best_shape, a, b)
        corrected = [expected(law, s, Q(2), Q(3), True) for s in TREES]
        assert all(corrected[TREES.index(C)] < v for s, v in zip(TREES, corrected) if s != C)
        blaw = balanced_law(x, y)
        corrected_b = [expected(blaw, s, Q(2), Q(3), True) for s in TREES]
        assert all(corrected_b[TREES.index(B)] < v for s, v in zip(TREES, corrected_b) if s != B)
        witnesses.append({"X": str(x), "Y": str(y),
                          "ordinary_true_minus_balanced": str(expected(law, C)-expected(law, B)),
                          "normalized_true_minus_balanced": str(expected(law, C, Q(1, 3), Q(1, 2))
                                                                 -expected(law, B, Q(1, 3), Q(1, 2)))})
    return {"rooted_topologies": 15, "cost_pairs": 225, "witnesses": witnesses,
            "status": "exact checks passed; universal statements are proved in Lean"}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
