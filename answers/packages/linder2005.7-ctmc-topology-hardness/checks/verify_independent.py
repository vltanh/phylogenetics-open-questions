"""Exact synthetic checks for pair factorization and clock-compatible witnesses."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random
from verify import determinant, optimum_changes, pattern_table

ROOT = 0
PARENTS = ((0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6))
LEAVES = (3, 4, 5, 6)


def elimination_det(matrix):
    rows = [list(row) for row in matrix]
    answer = F(1)
    for k in range(len(rows)):
        pivot = next((i for i in range(k, len(rows)) if rows[i][k]), None)
        if pivot is None:
            return F(0)
        if pivot != k:
            rows[pivot], rows[k] = rows[k], rows[pivot]
            answer = -answer
        a = rows[k][k]
        answer *= a
        for i in range(k + 1, len(rows)):
            coefficient = rows[i][k] / a
            for j in range(k, len(rows)):
                rows[i][j] -= coefficient * rows[k][j]
    return answer


def probability(root, matrices, observed):
    children = {}
    for i, (u, v) in enumerate(PARENTS):
        children.setdefault(u, []).append((v, matrices[i]))

    def message(u):
        alternatives = tuple(message(v) for v, _ in children.get(u, ()))
        if u in observed:
            return tuple(int(i == observed[u]) for i in range(len(root)))
        return tuple(prod(sum(p * m for p, m in zip(matrix[i], msg, strict=True))
                          for (_, matrix), msg in zip(children.get(u, ()), alternatives, strict=True))
                     for i in range(len(root)))

    return sum(p * m for p, m in zip(root, message(ROOT), strict=True))


def check_pair_law():
    rng = Random(21)
    for r in (2, 3, 4):
        for _ in range(4):
            root = [F(2*(j+1), r*(r+1)) for j in range(r)]
            matrices = []
            for _edge in PARENTS:
                matrix = [[rng.randrange(1, 13) for j in range(r)] for i in range(r)]
                matrices.append([[F(x, sum(row)) for x in row] for row in matrix])
            for u, v in combinations(LEAVES, 2):
                joint = [[probability(root, matrices, {u: i, v: j}) for j in range(r)]
                         for i in range(r)]
                left, right = (u - 1) // 2, (v - 1) // 2
                path = (u - 1, v - 1)
                if left == right:
                    incoming = matrices[left - 1]
                    middle = [sum(root[i] * incoming[i][j] for i in range(r)) for j in range(r)]
                else:
                    middle = root
                    path += (left - 1, right - 1)
                exact = elimination_det(joint)
                assert exact == determinant(joint)
                assert exact == prod(middle) * prod(elimination_det(matrices[e]) for e in path)


def check_clock_witness():
    for r in (2, 3, 4):
        for pi in ([F(1,r)] * r, [F(2*(j+1), r*(r+1)) for j in range(r)]):
            base = F(319, 320)
            durations = (2, 1, 1, 1, 2, 2)
            assert durations[0] + durations[2] == durations[1] + durations[4]
            matrices = [[[base**t * int(i == j) + (1-base**t)*pi[j] for j in range(r)]
                         for i in range(r)] for t in durations]
            p, d = min(pi) * (1-base), base**max(durations)
            weights = pattern_table(pi, matrices)
            for pattern in product(range(r), repeat=len(LEAVES)):
                value = probability(pi, matrices, dict(zip(LEAVES, pattern, strict=True)))
                assert value == weights[pattern]
                if len(set(pattern)) == 1:
                    assert value >= pi[pattern[0]] * d**len(PARENTS)
                else:
                    assert value >= min(pi) * p**optimum_changes(pattern, r) * d**len(PARENTS)


if __name__ == '__main__':
    check_pair_law()
    check_clock_witness()
    print("PASS: independent exact leaf-pair determinants and clock-compatible witness weights")
