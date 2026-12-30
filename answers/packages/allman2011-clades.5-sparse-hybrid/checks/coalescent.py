"""Kingman calculation for rational branch survival probabilities."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb


def join(a, b):
    return tuple(sorted((a, b), key=repr))


def canonical(forest):
    return tuple(sorted(forest, key=repr))


def leaves(t):
    if isinstance(t, int):
        return 1 << t
    return leaves(t[0]) | leaves(t[1])


def clades(t, root=True):
    if isinstance(t, int):
        return set()
    out = clades(t[0], False) | clades(t[1], False)
    if not root:
        out.add(leaves(t))
    return out


@lru_cache(None)
def one_step(forest):
    out = defaultdict(Q)
    for i, j in combinations(range(len(forest)), 2):
        dest = canonical(
            [t for k, t in enumerate(forest) if k not in (i, j)]
            + [join(forest[i], forest[j])]
        )
        out[dest] += Q(1, comb(len(forest), 2))
    return dict(out)


def count_transition(k, ell, s):
    rates = {j: comb(j, 2) for j in range(ell, k + 1)}
    prefactor = 1
    for j in range(ell + 1, k + 1):
        prefactor *= rates[j]
    total = Q(0)
    for j in range(ell, k + 1):
        denominator = 1
        for u in range(ell, k + 1):
            if u != j:
                denominator *= rates[u] - rates[j]
        total += s ** rates[j] / denominator
    return prefactor * total


@lru_cache(None)
def branch(forest, s):
    k = len(forest)
    layer = {forest: Q(1)}
    out = defaultdict(Q)
    for ell in range(k, 0, -1):
        g = count_transition(k, ell, s)
        assert g >= 0
        for f, probability in layer.items():
            out[f] += g * probability
        if ell > 1:
            nxt = defaultdict(Q)
            for f, probability in layer.items():
                for dest, w in one_step(f).items():
                    nxt[dest] += probability * w
            layer = dict(nxt)
    assert sum(out.values()) == 1
    return dict(out)


def species_distribution(tree, survivals):
    def below(t, root=False):
        if isinstance(t, int):
            return {(t,): Q(1)}
        raw = defaultdict(Q)
        for (a, pa), (b, pb) in product(below(t[0]).items(), below(t[1]).items()):
            raw[canonical(a + b)] += pa * pb
        out = defaultdict(Q)
        for forest, probability in raw.items():
            for dest, w in branch(
                forest, Q(0) if root else survivals[leaves(t)]
            ).items():
                out[dest] += probability * w
        return dict(out)

    return {f[0]: p for f, p in below(tree, True).items() if p}


def marginals(law):
    out = defaultdict(Q)
    for t, p in law.items():
        for c in clades(t):
            out[c] += p
    return dict(out)


@lru_cache(None)
def rooted_trees(labels):
    labels = tuple(labels)
    if len(labels) == 1:
        return (labels[0],)
    rest = labels[1:]
    out = []
    for bits in range(1 << len(rest)):
        left = (labels[0],) + tuple(x for i, x in enumerate(rest) if bits & (1 << i))
        right = tuple(x for i, x in enumerate(rest) if not bits & (1 << i))
        if not right:
            continue
        for a, b in product(rooted_trees(left), rooted_trees(right)):
            out.append(join(a, b))
    return tuple(out)
