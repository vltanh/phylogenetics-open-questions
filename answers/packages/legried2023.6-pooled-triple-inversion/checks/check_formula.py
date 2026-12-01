#!/usr/bin/env python3
"""Exact independent check: enumerate colored gene-tree leaves and their LCAs."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import math
from evaluate import dispersion, probabilities, recover

P = {0: F(1, 5), 1: F(1, 2), 2: F(3, 10)}
MEAN = sum(n * p for n, p in P.items())
SECOND = sum(n * n * p for n, p in P.items())


def join(left, right):
    if left is None:
        return right
    if right is None:
        return left
    return left, right


def chain(items):
    result = None
    for item in items:
        result = join(result, item)
    return result


@lru_cache(None)
def stems(n):
    if n == 0:
        return (None,)
    if n == 1:
        return ("tip",)
    return tuple((l, r) for k in range(1, n) for l in stems(k) for r in stems(n-k))


def populate(stem, xs, terminal):
    if stem is None:
        return None
    if stem == "tip":
        x = next(xs)
        ab = chain(join(chain(["A"] * terminal[0]), chain(["B"] * terminal[1]))
                   for _ in range(x))
        return join(ab, chain(["C"] * terminal[2]))
    return join(populate(stem[0], xs, terminal), populate(stem[1], xs, terminal))


def paths(tree, path=()):
    if tree is None:
        return []
    if isinstance(tree, str):
        return [(tree, path)]
    return paths(tree[0], path+(0,)) + paths(tree[1], path+(1,))


def lca_depth(a, b):
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return i
    return min(len(a), len(b))


def observed(tree):
    leaves = paths(tree)
    groups = {c: [p for color, p in leaves if color == c] for c in "ABC"}
    a, b, c = [len(groups[x]) for x in "ABC"]
    topology = {"AB": 0, "AC": 0, "BC": 0}
    for pa, pb, pc in product(*(groups[x] for x in "ABC")):
        depths = {"AB": lca_depth(pa, pb), "AC": lca_depth(pa, pc), "BC": lca_depth(pb, pc)}
        winners = [x for x, d in depths.items() if d == max(depths.values())]
        assert len(winners) == 1
        topology[winners[0]] += 1
    assert sum(topology.values()) == a*b*c
    return [a, b, c, a*b, a*c, b*c, topology["AB"], topology["AC"], topology["BC"]]


def exact_expectation(stem, n, terminal):
    result = [F(0) for _ in range(9)]
    for xs in product(P, repeat=n):
        weight = math.prod(P[x] for x in xs)
        values = observed(populate(stem, iter(xs), terminal))
        result = [x + weight*y for x, y in zip(result, values)]
    return result


def formula(n, terminal):
    a, b, c = map(F, terminal)
    m, s = MEAN, SECOND
    C = F(n**3 - 3*n*n + 2*n, 3)
    D = F(n**3 - n, 3)
    return [n*m*a, n*m*b, n*c, n*s*a*b+n*(n-1)*m*m*a*b,
            n*n*m*a*c, n*n*m*b*c, n*n*s*a*b*c+C*m*m*a*b*c,
            D*m*m*a*b*c, D*m*m*a*b*c]


def main():
    checks = 0
    for n in range(5):
        for stem in stems(n):
            for terminal in [(1, 1, 1), (2, 1, 2)]:
                actual = exact_expectation(stem, n, terminal)
                assert actual == formula(n, terminal), (n, stem, terminal, actual)
                checks += 1
    mixture = {1: F(1, 10), 2: F(2, 10), 3: F(3, 10), 4: F(4, 10)}
    moment = lambda k: sum(p * (n+1) * n**k for n, p in mixture.items())
    scores = [F(0), F(0), F(0)]
    for n, p in mixture.items():
        raw = exact_expectation(stems(n)[-1], n, (2, 1, 2))[-3:]
        scores = [x+p*(n+1)*y for x, y in zip(scores, raw)]
    tau = SECOND / MEAN**2 - 1
    d = (moment(3)-moment(1)) / (3*(moment(3)+tau*moment(2)))
    assert scores[1]/sum(scores) == d == scores[2]/sum(scores)
    signal = (scores[0]-scores[1])/sum(scores)
    assert (signal*moment(3)-moment(1))/(moment(2)*(1-signal)) == tau
    for birth, death in [(1, 1), (0.2, 0.7), (0.7, 0.2), (0, 0.7), (0.7, 0)]:
        for time in [0, 0.2, 2, 10]:
            tau = dispersion(birth, death, time)
            result = probabilities(2, 4, 8, tau)
            back = recover(2, 4, 8, result["signal"], birth, death)
            assert math.isclose(back["time"], time, rel_tol=1e-10, abs_tol=1e-10)
    print(f"PASS: {checks} exact genealogy/terminal cases, weighted mixture, and 20 numerical inverse cases")


if __name__ == "__main__":
    main()
