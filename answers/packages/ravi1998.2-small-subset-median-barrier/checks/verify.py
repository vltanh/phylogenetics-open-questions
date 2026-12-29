"""Verify finite star bounds, tied median closure and literal edit costs."""

import random
import sys
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

from check_reduction import main as reference_checks

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from witness import describe, instance


def edit(a, b, table):
    gap = len(table) - 1
    row = [0]
    for x in b:
        row.append(row[-1] + table[gap][x])
    for x in a:
        old = row
        row = [old[0] + table[x][gap]]
        for i, y in enumerate(b):
            row.append(
                min(
                    old[i] + table[x][y],
                    old[i + 1] + table[x][gap],
                    row[-1] + table[gap][y],
                )
            )
    return row[-1]


def medians(matrix, demand):
    values = [sum(row[x] for x in demand) for row in matrix]
    best = min(values)
    return {x for x, v in enumerate(values) if v == best}


def check_family(n, p, a):
    obj = instance(n, p, a)
    table = obj["score"]
    assert len(table) == obj["letters"] + 1
    for i, row in enumerate(table):
        for j, d in enumerate(row):
            assert (d == 0) == (i == j)
            assert d == table[j][i]
            assert all(d <= row[k] + table[k][j] for k in range(len(table)))
    leaves = [obj["symbols"].index(label) for [label] in obj["leaves"]]
    labels = range(obj["letters"])
    metric = [[edit((i,), (j,), table) for j in labels] for i in labels]
    assert metric == [r[:-1] for r in table[:-1]]
    pool = set()
    for k in range(1, p + 1):
        for demand in combinations(leaves, k):
            pool.update(medians(metric, demand))
    assert pool == set(labels) - {0}
    sums = [sum(r[i] for i in leaves) for r in metric]
    assert min(sums) == sums[0] == obj["optimum"]
    assert min(sums[x] for x in pool) == obj["restricted"]
    assert Fraction(min(sums[x] for x in pool), min(sums)) == Fraction(obj["ratio"])
    assert Fraction(obj["ratio"]) < Fraction(obj["supremum"])

    rng = random.Random(117 * n + 9 * p + a)
    for k in range(1, p + 1):
        if n <= 5:
            demands = combinations_with_replacement(sorted(pool), k)
        else:
            demands = [rng.choices(sorted(pool), k=k) for _ in range(40)]
        for demand in demands:
            assert medians(metric, demand) <= pool
    words = [()]
    if n <= 5:
        words.extend(product(labels, repeat=2))
    for _ in range(40):
        words.append(tuple(rng.choices(labels, k=rng.randrange(2, 8))))
    for w in words:
        for y in pool:
            assert edit(w, (y,), table) > metric[0][y]


def check_upper():
    rng = random.Random(1998)
    for n in range(3, 9):
        for _ in range(18):
            size = n + 2
            matrix = [[0] * size for _ in range(size)]
            for i, j in combinations(range(size), 2):
                matrix[i][j] = matrix[j][i] = rng.randrange(1, 40)
            for k, i, j in product(range(size), repeat=3):
                matrix[i][j] = min(matrix[i][j], matrix[i][k] + matrix[k][j])
            leaves = rng.choices(range(size), k=n)
            costs = [sum(row[i] for i in leaves) for row in matrix]
            best = min(costs)
            pool = set(leaves)
            for p in range(2, n):
                # The worst permitted tie choice for a subset has maximum full-star cost.
                tie_cost = min(costs[i] for i in leaves)
                for demand in combinations(leaves, p):
                    tied = medians(matrix, demand)
                    pool.update(tied)
                    tie_cost = min(tie_cost, max(costs[i] for i in tied))
                bound = min(2 * n - 2, 3 * n - 2 * p)
                assert n * tie_cost <= bound * best
                if best:
                    assert n * min(costs[i] for i in pool) < bound * best


def main():
    reference_checks()
    check_upper()
    for n in range(3, 9):
        for p in range(2, n):
            check_family(n, p, n + 1)
            check_family(n, p, 10 * n)
            for q in (1, 2, 10, 1000):
                bound = min(2 * n - 2, 3 * n - 2 * p)
                item = describe(n, p, n + q * bound)
                assert (q * bound - 1) * item["optimum"] < q * n * item["restricted"]
    print("Star optima, weighted edit costs, all ties and iterated medians passed.")


if __name__ == "__main__":
    main()
