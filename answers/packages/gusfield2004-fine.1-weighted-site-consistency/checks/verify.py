"""Compare scores, witnesses, and marginal counts with all column subsets."""
from itertools import permutations
from random import Random
import argparse

from site_consistency import optimize


def check(matrix, weights, order=None, executable=None):
    result = optimize(matrix, weights, order, executable, count=True)
    supports = [{i for i, row in enumerate(matrix) if row[j]} for j in range(len(weights))]
    edges = [(i, j) for i, a in enumerate(supports) for j, b in enumerate(supports[:i])
             if a & b and a - b and b - a]
    best, winners = -1, []
    for mask in range(1 << len(weights)):
        if any(mask >> i & mask >> j & 1 for i, j in edges):
            continue
        score = sum(w for i, w in enumerate(weights) if mask >> i & 1)
        if score > best:
            best, winners = score, []
        if score == best:
            winners.append(mask)
    assert result["deletion_cost"] == sum(weights) - best
    assert sum(1 << j for j in result["retained"]) in winners
    assert result["optimum_count"] == len(winners)
    assert result["retention_counts"] == [sum(mask >> j & 1 for mask in winners)
                                          for j in range(len(weights))]


def run(executable):
    intervals = [(a, b) for a in range(4) for b in range(a, 4)]
    for mask in range(1 << len(intervals)):
        family = [s for j, s in enumerate(intervals) if mask >> j & 1]
        rows = [[int(a <= i <= b) for a, b in family] for i in range(4)]
        check(rows, [1] * len(family), list(range(4)))
    rng = Random(2004)
    for trial in range(140):
        n, m = rng.randrange(1, 9), rng.randrange(1, 12)
        sets = []
        for j in range(m):
            a, b = sorted([rng.randrange(n), rng.randrange(n)])
            sets.append(range(a, b + 1) if rng.randrange(5) else ())
        order = list(range(n))
        rng.shuffle(order)
        rows = [[int(i in s) for s in sets] for i in order]
        weights = [rng.randrange(1, 7) for j in range(m)]
        check(rows, weights, [order.index(i) for i in range(n)])
        if executable:
            check(rows, weights, executable=executable)
    check([], [4, 7], [])
    check([[], [], []], [], [2, 1, 0])
    if executable:
        # Three overlapping supports with no common linear row order.
        bad = [[1, 1, 0], [1, 0, 1], [0, 1, 1]]
        try:
            optimize(bad, order_tool=executable)
        except ValueError as e:
            assert "no consecutive" in str(e)
        else:
            raise AssertionError("unorderable triangle accepted")
        # For all labelled three-row, three-column matrices, verify recognition
        # independently by all six row orders. Check all eight subsets on successes.
        accepted = 0
        for mask in range(512):
            rows = [[(mask >> (3*i+j)) & 1 for j in range(3)] for i in range(3)]
            possible = any(all([rows[i][j] for i in p] != [1, 0, 1] for j in range(3))
                           for p in permutations(range(3)))
            if possible:
                check(rows, [1, 2, 3], executable=executable)
                accepted += 1
            else:
                try:
                    optimize(rows, order_tool=executable)
                except ValueError:
                    continue
                raise AssertionError("recognizer accepted impossible order")
        print(f"all 512 raw matrices checked ({accepted} accepted)")
    print("1024 interval families, 140 weighted instances and both empty dimensions passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--order-tool")
    run(parser.parse_args().order_tool)
