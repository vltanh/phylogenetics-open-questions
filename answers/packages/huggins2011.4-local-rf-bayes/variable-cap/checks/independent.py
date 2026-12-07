"""Compare the solvers with graph-derived trees and exact rational losses."""
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from binary_consensus import solve_binary
from solver import solve


def graph_splits(edges, taxa):
    anchor = taxa - 1
    result = set()
    for edge in edges:
        side = {edge[0]}
        stack = list(side)
        while stack:
            node = stack.pop()
            for left, right in edges:
                if (left, right) == edge:
                    continue
                other = right if node == left else left if node == right else node
                if other not in side:
                    side.add(other)
                    stack.append(other)
        leaves = side & set(range(taxa))
        if anchor in leaves:
            leaves = set(range(taxa)) - leaves
        if 2 <= len(leaves) < taxa - 1:
            result.add(sum(1 << leaf for leaf in leaves))
    return frozenset(result)


def graph_binary(taxa):
    graphs = [((0, -1), (1, -1), (2, -1))]
    for leaf in range(3, taxa):
        branch = 1 - leaf
        graphs = [
            graph[:i] + graph[i + 1:] + ((a, branch), (b, branch), (leaf, branch))
            for graph in graphs
            for i, (a, b) in enumerate(graph)
        ]
    splits = {graph_splits(graph, taxa) for graph in graphs}
    assert len(splits) == len(graphs)
    return splits


def score(candidate, observations, weights, cap):
    return sum(w * min(cap, len(candidate ^ tree))
               for tree, w in zip(observations, weights, strict=True))


def test_cover():
    rng = random.Random(10196)
    for taxa in range(3, 8):
        binary = graph_binary(taxa)
        unresolved = sorted({
            frozenset(S)
            for tree in binary
            for size in range(len(tree) + 1)
            for S in combinations(sorted(tree), size)
        }, key=sorted)
        for _ in range(18):
            profile = rng.choices(unresolved, k=9)
            weights = [Fraction(rng.randrange(8), rng.randrange(1, 8)) for _ in profile]
            weights[0] += 1
            cap = Fraction(rng.randrange(1, 30), rng.randrange(1, 7))
            answer = solve_binary(taxa, profile, weights, cap)
            tree = frozenset(answer["nontrivial_splits"])
            assert tree in binary
            literal = min(score(T, profile, weights, cap) for T in binary)
            assert literal == Fraction(answer["weighted_total_loss"]) == score(tree, profile, weights, cap)


def test_paired():
    rng = random.Random(11232)
    for m, d in ((1, 1), (2, 5), (4, 4), (5, 2)):
        for _ in range(12):
            A = [[rng.choice((-1, 1)) for _ in range(d)] for _ in range(m)]
            bound = max(
                sum(u[i] * A[i][j] * x[j] for i in range(m) for j in range(d))
                for u in product((-1, 1), repeat=m)
                for x in product((-1, 1), repeat=d)
            )
            answer = solve(A)
            x = answer["signs"]
            pair_distance = [
                2 * sum(left != right for left, right in zip(x, row, strict=True))
                for a in A for row in (a, [-v for v in a])
            ]
            assert 2 * m * d - bound == answer["total_loss"] == sum(min(d, v) for v in pair_distance)
            taxa = ["s"] + [label + str(j) for j in range(1, d+1) for label in "abc"]
            sides = frozenset(sum(1 << taxa.index(label) for label in cluster)
                              for cluster in answer["nontrivial_splits"])
            if d <= 2:
                assert sides in graph_binary(3*d+2)


if __name__ == "__main__":
    test_cover()
    test_paired()
    print("Independent graph trees and literal weighted risks agree with both exact solvers.")
