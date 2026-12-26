#!/usr/bin/env python3
"""Enumerate the historical weighted decoder's paths on the synthetic sample."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations

ANCHOR = ((0, 0), (1, 0), (2, 0), (3, 0))
X1, X2, Y1, Y2 = ((0, 1),), ((0, 2),), ((1, 1),), ((1, 2),)
TOY = (
    (ANCHOR, X1 + Y1, X2, Y2),
    (ANCHOR, Y1, X1 + Y2, X2),
    (ANCHOR, X1, X2 + Y1, Y2),
    (ANCHOR, X1, Y1, X2 + Y2),
)


def pairs(alignment):
    return set(pair for column in alignment for pair in combinations(sorted(column), 2))


def length_vector(alignment):
    counts = [0]*(1 + max(i for c in alignment for i, _ in c))
    for column in alignment:
        assert column and len({row for row, _ in column}) == len(column)
        for row, residue in column:
            assert residue == counts[row]
            counts[row] += 1
    return tuple(counts)


def meet(reference, decoded):
    positions = {r: j for j, column in enumerate(decoded) for r in column}
    result = []
    for column in reference:
        pieces = defaultdict(list)
        for r in column:
            pieces[positions[r]].append(r)
        result.extend(tuple(group) for group in pieces.values())
    return tuple(result)


def paths(sample):
    edges = defaultdict(set)
    finish = length_vector(sample[0])
    start = (0,)*len(finish)
    for alignment in sample:
        assert length_vector(alignment) == finish
        used = list(start)
        for column in alignment:
            source = tuple(used)
            for row, _ in column:
                used[row] += 1
            edges[source].add((tuple(used), column))

    @cache
    def visit(state):
        if state == finish:
            return ((),)
        return tuple((column, *tail) for dest, column in sorted(edges[state]) for tail in visit(dest))

    return visit(start)


def classify(reference, decoded, structural, evolutionary):
    misses = pairs(reference) - pairs(decoded)
    structure = pairs(structural)
    evolution = pairs(evolutionary)
    return (len(misses - structure),
            len((misses & structure) - evolution),
            len(misses & structure & evolution))


def mean(values):
    return sum(values, Fraction(0))/len(values)


def verify():
    counts = Counter(column for alignment in TOY for column in alignment)
    candidates = paths(TOY)
    weights = {a: sum(len(c)*counts[c] for c in a) for a in candidates}
    assert max(weights.values()) == 24
    winners = [a for a in candidates if weights[a] == 24]
    assert len(winners) == 1 and sorted(weights.values()) == [20, 22, 22, 22, 22, 24]
    for decoded in winners:
        assert len(decoded) == 5
        assert pairs(decoded) == pairs((ANCHOR,))
        for reference in TOY:
            assert len(reference) == 4 and len(pairs(reference)) == 7
            assert Fraction(len(pairs(reference) & pairs(decoded)), len(pairs(reference))) == Fraction(6, 7)
            overlap = meet(reference, decoded)
            assert length_vector(overlap) == length_vector(reference)
            assert pairs(overlap) == pairs(reference) & pairs(decoded)
            assert classify(reference, decoded, overlap, overlap) == (1, 0, 0)
            assert classify(reference, decoded, reference, overlap) == (0, 1, 0)
            assert classify(reference, decoded, reference, reference) == (0, 0, 1)

            def recall(alignment):
                return Fraction(len(pairs(reference) & pairs(alignment)), len(pairs(reference)))

            draw_recall = mean([recall(a) for a in TOY])
            assert 1 - recall(decoded) == (1 - draw_recall) + (draw_recall - recall(decoded))
            assert draw_recall - recall(decoded) == Fraction(1, 28)
            expansion = Fraction(len(decoded), len(reference))
            draw_expansion = mean([Fraction(len(a), len(reference)) for a in TOY])
            assert draw_expansion == 1 and expansion - draw_expansion == Fraction(1, 4)
    for world in TOY:
        assert paths((world,)*4) == (world,)
    print({"compatible_paths": len(candidates), "maximizers": len(winners),
           "maximum_weight_integer": 24, "precision": "1", "recall": "6/7",
           "expansion": "5/4", "same_draw_recall_change": "1/28"})


def window(n):
    anchor = ((0, 0), (1, 0))

    def block(a, b):
        return tuple((i, int(i < 2)) for i in range(a, b))

    def draw(j):
        cols = (anchor, block(0, j), block(j, j+1), block(j+1, j+2), block(j+2, n))
        return tuple(filter(bool, cols))

    sample = [draw(j) for j in range(n-1)]
    counts = Counter(c for row in sample for c in row)
    assert counts[anchor] == n-1
    assert all(v == (2 if len(c) == 1 else 1) for c, v in counts.items() if c != anchor)
    # Each state is a prefix of the tail in row order after the anchor.
    edges = defaultdict(set)
    for j, row in enumerate(sample, 1):
        assert length_vector(row) == (2, 2)+(1,)*(n-2)
        assert len(row) == 3+(j > 1)+(j+1 < n)
        assert 4*len(pairs(row)) == 4+(n-2)*(n-4)+(2*j-n)**2
        lower = 4+(n-2)*(n-4)+n%2
        assert 4*len(pairs(row)) >= lower
        if j == n//2:
            assert 4*len(pairs(row)) == lower and len(row) == 5
        if n == 25:
            assert 122 <= len(pairs(row))
        k = 0
        for c in row[1:]:
            assert c == block(k, k+len(c))
            edges[k].add(c)
            k += len(c)
        assert k == n
    opt = {n: (0, 0)}
    for k in reversed(range(n)):
        assert block(k, k+1) in edges[k]
        options = [(len(c)*counts[c]+opt[k+len(c)][0], len(c)) for c in edges[k]]
        opt[k] = max(options)
        assert opt[k] == (2*(n-k), 1)
    assert 2*counts[anchor]+opt[0][0] == 4*n-2


def verify_conflicts():
    from conflicts import bound
    grid = [(i, j) for i in range(3) for j in range(3)]
    for k in range(len(grid)+1):
        for token in combinations(grid, k):
            for weighted in (list(token), list(token)+list(token[:2])):
                w = Counter(weighted)
                best = max(sum(w[v] for v in chain)
                           for r in range(4) for chain in combinations(token, r)
                           if all(i < a and j < b for (i,j), (a,b) in zip(chain, chain[1:])))
                assert bound(weighted) == len(weighted)-best


if __name__ == "__main__":
    verify()
    for n in range(4, 51):
        window(n)
    verify_conflicts()
    from family import verify as verify_spread
    verify_spread()
