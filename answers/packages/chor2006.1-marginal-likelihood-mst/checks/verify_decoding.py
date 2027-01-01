"""Check partial component purchases, orientation and binary decoding by exact sums."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random

from verify_mesh import sample


def vertices(edges):
    return {z for a, b, _ in edges for z in (a, b)}


def transpose(K):
    return tuple(zip(*K))


def multiply(K, L):
    return tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                       for col in transpose(L)) for row in K)


def degrees(edges):
    return {v: sum(v in (a, b) for a, b, _ in edges) for v in vertices(edges)}


def probability(edges, fixed, r):
    """Remove the uniform root factor. Reverse traversals use the transpose."""
    hidden = sorted(vertices(edges) - fixed.keys())
    total = Q()
    for states in product(range(r), repeat=len(hidden)):
        x = fixed | dict(zip(hidden, states, strict=True))
        total += prod(K[x[a]][x[b]] for a, b, K in edges)
    return total


def parts(edges):
    pool = list(edges)
    while pool:
        cluster = [pool.pop()]
        for a, b, _ in cluster:
            for edge in pool[:]:
                if a in edge[:2] or b in edge[:2]:
                    cluster.append(edge)
                    pool.remove(edge)
        yield cluster


def lift(edges, terminals, r):
    I = tuple(tuple(Q(a == b) for b in range(r)) for a in range(r))
    next_id = max(vertices(edges)) + 1
    edges = list(edges)

    def incident(v):
        return [(a, b, K) if v == a else (b, a, transpose(K))
                for a, b, K in edges if v in (a, b)]

    def splice(v, fresh):
        selected = incident(v)[:2]
        ends = {z for _, z, _ in selected}
        edges[:] = [(a, b, K) for a, b, K in edges
                    if not (a == v and b in ends or b == v and a in ends)]
        (_, a, L), (_, b, R) = selected
        if fresh is None:
            edges.append((a, b, multiply(transpose(L), R)))
        else:
            edges.extend(((fresh, a, L), (fresh, b, R), (fresh, v, I)))

    for v in sorted(vertices(edges) - terminals):
        if len(incident(v)) == 2:
            splice(v, None)
    for v in sorted(terminals):
        if len(incident(v)) > 1:
            w = next_id
            next_id += 1
            edges[:] = [(w if a == v else a, w if b == v else b, K) for a, b, K in edges]
            edges.append((v, w, I))
    for v in sorted(vertices(edges)):
        while len(incident(v)) > 3:
            splice(v, next_id)
            next_id += 1
    assert all(d == (1 if v in terminals else 3) for v, d in degrees(edges).items())
    return edges


def verify():
    r = 3
    rng = Random(408)
    terminals = set(range(4))
    shapes = ([(0, 4), (4, 1), (5, 4), (2, 5), (5, 3)], [(1, 2)],
              [(0, 6), (6, 2), (3, 6)])
    groups = [[(a, b, sample(r, 5, rng)) for a, b in edges] for edges in shapes]
    pool = [e for group in groups for e in group]
    marginals = {}
    split = False
    for n in range(3, 7):
        for selected in combinations(pool, n):
            deg = degrees(selected)
            if len(deg) != n+1 or not terminals <= deg.keys():
                continue
            if any(deg[v] < 2 for v in deg.keys()-terminals) or len(list(parts(selected))) != 1:
                continue
            restrictions = []
            for index, group in enumerate(groups):
                pieces = list(parts([e for e in selected if e in group]))
                split |= len(pieces) > 1
                for piece in pieces:
                    observed = sorted(vertices(piece) & terminals)
                    assert len(observed) >= 2
                    restrictions.append((index, observed))
            decoded = lift(selected, terminals, r)
            for x in product(range(r), repeat=len(terminals)):
                mass = Q(1)
                for index, subset in restrictions:
                    fixed = {i: x[i] for i in subset}
                    key = (index, tuple(fixed.items()))
                    if key not in marginals:
                        marginals[key] = probability(groups[index], fixed, r)
                    mass *= marginals[key]
                assert probability(decoded, dict(enumerate(x)), r) == mass
    assert split
    print("Partial purchases, disconnected parts, transposes and binary decoding passed.")


if __name__ == "__main__":
    verify()
