"""Direct finite-law and input checks for weighted transversal STAR."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
import random

from verify import enumerate_transversals, literal_average
from verify_coalescent import quartet
from transversal_star import (
    average_loci,
    parse_newick,
    random_selector,
    transversal_star,
    upgma,
)


def dist(matrix):
    return matrix[0][2] - matrix[0][1]


def matrix_key(matrix):
    return tuple(tuple(row) for row in matrix)


def analyze():
    x, u = Q(1, 3), Q(2, 3)
    regular, unusual, sampled = defaultdict(Q), defaultdict(Q), defaultdict(Q)
    mapping = {a: a for a in "ABCD"}
    duplicates = {"A1": "A", "A2": "A", "B": "B", "C": "C", "D": "D"}
    weights = {"A1": 3, "A2": 2, "B": 1, "C": 1, "D": 1}
    for tree, p in quartet(x):
        regular[matrix_key(literal_average(tree, mapping))] += p
    R = Q(0)
    for tree, p in quartet(x, u):
        expected = literal_average(tree, duplicates, weights)
        names, matrix = transversal_star(tree, duplicates, sample_weights=weights)
        assert matrix == expected
        unusual[matrix_key(matrix)] += p
        for q, selected in enumerate_transversals(tree, duplicates, weights):
            sampled[matrix_key(selected)] += p * q
            R += p * q * (dist(selected) - dist(matrix)) ** 2
    assert sampled == regular and sum(unusual.values()) == 1
    mu = sum(p * dist(matrix) for matrix, p in regular.items())
    V = sum(p * (dist(matrix) - mu) ** 2 for matrix, p in regular.items())
    assert 0 < R < V and mu > 0
    assert sum(p * dist(matrix) for matrix, p in unusual.items()) == mu
    assert sum(p * (dist(matrix) - mu) ** 2 for matrix, p in unusual.items()) == V - R

    def check_share(w):
        risk = error = Q(0)
        for (a, p), (b, q) in product(regular.items(), unusual.items()):
            score = (1 - w) * dist(a) + w * dist(b)
            error += p * q * (score <= 0)
            risk += p * q * (score - mu) ** 2
        assert risk == (1 - w) ** 2 * V + w**2 * (V - R)
        assert error <= risk / (risk + mu**2)
        return risk

    optimal = V / (2 * V - R)
    assert Q(1, 2) < optimal < 1
    oracle = check_share(optimal)
    equal = check_share(Q(1, 2))
    assert oracle < equal < check_share(Q(1, 3)) < check_share(Q(0))
    for share in [Q(k, 12) for k in range(13)]:
        assert check_share(share) == oracle + (2 * V - R) * (share - optimal) ** 2

    def outputs(second):
        law = defaultdict(Q)
        for (a, p), (b, q) in product(regular.items(), second.items()):
            combined = [[(u + v) / 2 for u, v in zip(row, other)]
                        for row, other in zip(a, b)]
            law[upgma(names, combined)] += p * q
        return law

    assert outputs(sampled) == outputs(regular)


def input_checks():
    tree = parse_newick("((('A,1':1.2e-3,B)90:1,'A''2'),(C,D))r;")
    ids = {"A,1": "A", "A'2": "A", "B": "B", "C": "C", "D": "D"}
    weights = dict(zip(ids, [0, 1, 3, 4, 5]))
    chosen = random_selector(tree, ids, weights, random.Random(10))
    assert chosen["A,1"] == 0 and chosen["A'2"] == 1
    expected = literal_average(tree, ids, weights)
    assert average_loci([tree], ids, sample_weights=weights,
                        rng=random.Random(8))[1] == expected
    assert average_loci([tree], ids, sample_weights=weights)[1] == expected
    for n in (2, 1200):
        names = [f"A{i}" for i in range(n)] + ["B"]
        text = "(" * n + names[0] + "".join("," + a + ")" for a in names[1:]) + ";"
        table = average_loci([parse_newick(text)], {a: a[0] for a in names})[1]
        assert table == [[0, 4], [4, 0]]

    def reject(func, *args, **kwargs):
        try:
            func(*args, **kwargs)
        except ValueError:
            return
        raise AssertionError("Invalid input accepted")

    for text in ["(A,B,C);", "('A,B);", "((A,B),);", "(A:NaN,B);", "(A,B);x", "(A);"]:
        reject(parse_newick, text)
    reject(average_loci, [tree], ids, [-1])
    reject(average_loci, [tree], ids, [0])
    reject(average_loci, [tree], {**ids, "E": "E"})
    reject(average_loci, [tree], ids, sample_weights={**weights, "B": 0})
    reject(average_loci, [tree], ids, sample_weights={**weights, "C": -1})
    reject(average_loci, [tree], ids, sample_weights={})
    reject(average_loci, [("B", "B")], ids)


if __name__ == "__main__":
    analyze()
    input_checks()
    print("Contrast risks, one-sided bounds, sampled output laws and inputs passed.")
