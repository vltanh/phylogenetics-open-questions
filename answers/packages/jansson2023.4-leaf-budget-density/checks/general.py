"""Cross-check arbitrary input with literal trees and restriction projections."""
from fractions import Fraction
from itertools import combinations, product
from random import Random
from solver import (EMPTY, dense, families, glue, leaves, mass, peel, read_tree, solve,
                    sparse, trace, clusters)
from verify import literal_score, trees


def test(taxa, k, triplets):
    exact = max(literal_score(T, triplets)
                for S in combinations(sorted(taxa), k) for T in trees(S))
    for run in (dense, sparse):
        val, tree = run(taxa, k, triplets)
        assert val == exact and literal_score(tree, triplets) == exact, (taxa, triplets, tree)
        assert len(leaves(tree)) == k and leaves(tree) <= set(taxa)
    for S in combinations(sorted(taxa), k):
        comb = peel(S, triplets)
        assert 3 * literal_score(comb, triplets) >= mass(S, triplets)


def test_glue():
    for a, b, c in product(range(4), repeat=3):
        if a + c > 5 or b + c > 5:
            continue
        C = frozenset(range(c))
        U = C | frozenset(range(c, c+a))
        V = C | frozenset(range(c+a, c+a+b))
        for H in families(U):
            for K in families(V):
                if trace(H, C) != trace(K, C):
                    continue
                G = glue(U, H, V, K)
                if U or V:
                    tree = read_tree(U | V, G)
                    assert frozenset(clusters(tree)) | {EMPTY} == G
                else:
                    assert G == {EMPTY}


def main():
    test_glue()
    rng = Random(18453)
    for n in range(1, 7):
        taxa = tuple(range(n))
        universe = [(a, b, z, Fraction(1)) for a, b in combinations(taxa, 2)
                    for z in taxa if z != a and z != b]
        if n <= 3:
            for mask in range(1 << len(universe)):
                R = [t for i, t in enumerate(universe) if mask >> i & 1]
                for k in range(1, n+1):
                    test(taxa, k, R)
        for _ in range(18):
            R = [(a, b, z, Fraction(rng.randrange(6), rng.randrange(1, 7)))
                 for a, b, z, _ in universe if rng.randrange(4) == 0]
            if R:
                R.append(rng.choice(R))
            for k in range(1, n+1):
                test(taxa, k, R)
    for _ in range(32):
        taxa = tuple(range(5))
        R = [(*rng.sample(taxa, 3), Fraction(rng.randrange(-3, 4), 2)) for _ in range(9)]
        for k in (2, 4, 5):
            val, T = sparse(taxa, k, R)
            expected = max(sum(w for a, b, c, w in R if {a, b, c} <= set(S)
                               and any(a in X and b in X and c not in X for X in H))
                           for S in combinations(taxa, k) for H in families(frozenset(S)))
            assert val == expected == literal_score(T, R)
    labels = (2, 7, 13, 19, 22, 73, 121, 2048, 3072)
    R = [(x, y, z, Fraction(2)) for x, y, z in zip(labels, labels[1:], labels[2:])]
    R += [(x, z, y, Fraction(3)) for x, y, z, _ in R]
    for k in range(1, len(labels)+1):
        optimum, T = sparse(labels, k, R)
        assert optimum == dense(labels, k, R)[0] == literal_score(T, R)
    example = {"taxa": [0, 1, 2, 3, 4, 5], "leaves": 4,
               "triplets": [[0, 1, 2], [0, 2, 1, 3], [0, 3, 1, 5], [4, 5, 3]]}
    for method in ("dense", "sparse", "auto"):
        result = solve(dict(example, method=method))
        assert result["score"] == "8"
    print("Tree scores, joins, integer budgets, repeated observations and greedy bounds verified.")


if __name__ == "__main__":
    main()
