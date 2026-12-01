#!/usr/bin/env python3
"""Check the finite matrix against independent whole-tree restrictions."""
from collections import deque
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from quartet_reduction import incidence, quintets, represent, transfer
from verify import binary_trees, prune_quintet, tree_adjacency


def quartet_split(edges, selected):
    taxa = list("01234")
    adj = tree_adjacency(taxa, edges)
    distance = {}
    for a in selected:
        distance[a] = {a: 0}
        queue = deque([a])
        while queue:
            v = queue.popleft()
            for u in adj[v]:
                if u not in distance[a]:
                    distance[a][u] = distance[a][v] + 1
                    queue.append(u)
    a, b, c, d = sorted(selected)
    pairs = [((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))]
    sums = [distance[x][y] + distance[z][w] for (x, y), (z, w) in pairs]
    assert sums.count(min(sums)) == 1
    return pairs[sums.index(min(sums))]


def exact_rank(matrix):
    a = [list(map(F, row)) for row in matrix]
    rank = 0
    for column in range(len(a[0])):
        pivot = next((i for i in range(rank, len(a)) if a[i][column]), None)
        if pivot is None:
            continue
        a[pivot], a[rank] = a[rank], a[pivot]
        z = a[rank][column]
        a[rank] = [x/z for x in a[rank]]
        for i in range(len(a)):
            if i != rank:
                z = a[i][column]
                a[i] = [x-z*y for x, y in zip(a[i], a[rank])]
        rank += 1
    return rank


def main():
    taxa = list("01234")
    qs = [(tuple(map(str, l)), str(c), tuple(map(str, r))) for l, c, r in quintets()]
    by_quintet = {prune_quintet(taxa, e, taxa): e for e in binary_trees(taxa)}
    a = incidence()
    for i, q in enumerate(qs):
        for j, p in enumerate(qs):
            actual = quartet_split(by_quintet[q], set(taxa) - {p[1]})
            assert a[i][j] == int(actual == tuple(sorted((p[0], p[2]))))
            assert a[i][j] == a[j][i]
            aa = sum(a[i][k]*a[k][j] for k in range(15))
            assert aa == 2*a[i][j] + 3*int(i == j) + 1 - int(i//3 == j//3)
    assert exact_rank(a) == 11
    for j in range(15):
        qweights = [F((i+2)*(j+1) % 11 - 5, i % 3 + 1) for i in range(15)]
        w = transfer(qweights)
        result = represent(list(map(str, w)))
        assert result["representable"]
        assert transfer(list(map(F, result["quartet_weights"]))) == w
    w = [int(i in {3, 6, 11, 14}) for i in range(15)]
    expanded = transfer(transfer(w))
    assert expanded == list(map(F, [12, 4, 4, 10, 5, 5, 10, 5, 5, 5, 5, 10, 5, 5, 10]))
    assert expanded.index(max(expanded)) == 0 and expanded.count(max(expanded)) == 1
    assert w[0] == 0 and max(w) == 1
    assert not represent(w)["representable"]
    print("PASS: 225 semantic restrictions; exact matrix identity and rank11; 15 inverses; zero-agreement counterexample.")


if __name__ == "__main__":
    main()
