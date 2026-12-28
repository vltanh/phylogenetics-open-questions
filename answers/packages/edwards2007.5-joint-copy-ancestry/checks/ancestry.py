"""Exact inference for a finite pedigree with linked binary sequences."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod


# Individuals 0,1 are sampled from A, 2,3 from B and 4,5 from C.
# Slot 2*i is the marker. Slot 2*i+1 can receive another copy.
TAXA = "AABBCC"
TOPOLOGIES = ("AB", "AC", "BC")
RATE = F(1, 1000)
Q = F(9, 16)


def layer(cherry, older, rate=RATE):
    """Generate joint maps. There is a pool of size two per parent population."""
    if not 0 <= rate <= F(1, 6):
        raise ValueError("event probability outside the simplex")
    if older:
        # Shared founder population for the older generation.
        pools = [0]*4
    else:
        pools = [0 if sp in cherry else 2 for sp in TAXA]
    n = len(pools)
    result = Counter()
    for offsets in product(range(2), repeat=n):
        parents = [a+b for a, b in zip(pools, offsets)]
        clean = tuple(s for i in parents for s in (2*i, 2*i+1))
        result[clean] += (1-6*rate)/2**n
        for event in ("hybrid", "migration", "loss", "duplicate", "transfer", "joint"):
            row = list(clean)
            if event in ("hybrid", "joint") and not older:
                target = 0
                alt = (2-pools[target])+offsets[target]
                row[0:2] = (2*alt, 2*alt+1)
            if event in ("migration", "joint") and not older:
                alt = (2-pools[1])+offsets[1]
                row[2:4] = (2*alt, 2*alt+1)
            if event in ("loss", "joint"):
                row[4] = None
            if event in ("duplicate", "joint"):
                row[5] = 2*parents[2]
            if event in ("transfer", "joint") and not older:
                row[7] = 2*((2-pools[3])+offsets[3])
            result[tuple(row)] += rate / 2**n
    assert sum(result.values()) == 1 and min(result.values()) >= 0
    return result


def histories(cherry, rate=RATE):
    first = layer(cherry, False, rate)
    last = layer(cherry, True, rate)
    for u, p in first.items():
        for v, r in last.items():
            if p*r:
                yield (u, v), p*r


def push_moments(old, distribution):
    n = len(next(iter(distribution)))
    moment = {}
    for i, j in product(range(n), repeat=2):
        factor = 1 if i == j else Q
        moment[i, j] = factor * sum(weight*old.get((m[i], m[j]), 0)
                                    for m, weight in distribution.items())
    return moment


def pair_table(cherry, rate=RATE):
    root = {(0, 0): F(1), (2, 2): F(1)}
    ancestral = push_moments(root, layer(cherry, True, rate))
    return push_moments(ancestral, layer(cherry, False, rate))


def parent_forest(history, observed):
    """Extract the ancestral forest and check observed absence without conditioning on survival."""
    children = defaultdict(set)
    for i, word in observed.items():
        x = i
        lineage = []
        for t, m in enumerate(history):
            y = m[x]
            if y is None:
                break
            lineage.append(((t+1, y), (t, x)))
            x = y
        present = len(lineage) == len(history) and x in (0, 2)
        if present != (word is not None):
            return None
        if present:
            for parent, child in lineage:
                children[parent].add(child)
    return children


def probability(history, observed):
    """Prune independent sites on a shared random genealogy conditional on the maps."""
    widths = {len(word) for word in observed.values() if word is not None}
    if len(widths) > 1:
        raise ValueError("word lengths disagree")
    forest = parent_forest(history, observed)
    if forest is None:
        return F(0)
    if not forest:
        return F(1)

    @cache
    def message(node, site):
        t, x = node
        if t == 0:
            return tuple(F(observed[x][site] == j) for j in (0, 1))
        children = [message(y, site) for y in forest[node]]
        return tuple(prod((7*v[j]+v[1-j])/8 for v in children) for j in (0, 1))

    roots = [x for x in forest if x[0] == len(history)]
    length = next(iter(widths))
    return prod(sum(message(r, s))/2 for r in roots for s in range(length))


def law(cherry, observed, rate=RATE):
    return sum(w * probability(h, observed) for h, w in histories(cherry, rate))


def posterior(families):
    """Equal prior weights on the candidate cherries."""
    weights = {k: prod(law(k, data) for data in families) for k in TOPOLOGIES}
    total = sum(weights.values())
    if not total:
        raise ValueError("data outside support")
    return {k: v/total for k, v in weights.items()}
