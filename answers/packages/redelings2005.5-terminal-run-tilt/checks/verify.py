"""Exact rational checks of path weights, normalizers and tree factorization."""

from fractions import Fraction as Q
from functools import cache
from itertools import product
import json

MOVES = "MID"
STEP = {i: {j: Q(1, 4) if i == j and i != "M" else Q(1, 8) for j in MOVES}
        for i in MOVES}
STOP = {i: 1 - sum(STEP[i].values()) for i in MOVES}
START = Q(1, 4)
EMPTY = Q(1, 4)
STATES = [(p, i) for p, i in product(range(3), MOVES) if p or i != "M"]
SWAP = str.maketrans("ID", "DI")


def count_runs(word):
    pieces = word.split("M")
    terminal = pieces[:1] if len(pieces) == 1 else [pieces[0], pieces[-1]]
    return sum(len(piece) > 0 and 1 + sum(a != b for a, b in zip(piece, piece[1:]))
               for piece in terminal)


def base_weight(word):
    if not word:
        return EMPTY
    weight = START
    for prev, move in zip(word, word[1:]):
        weight *= STEP[prev][move]
    return weight * STOP[word[-1]]


def phases(phase, move):
    if phase == 2:
        return () if move == "M" else (2,)
    return (1, 2) if move == "M" else (phase,)


def factor(eta, phase, previous, move):
    return eta if phase != 1 and move != "M" and previous != move else 1


def system(eta):
    initial = [START * factor(eta, p, "", j) if p in phases(0, j) else Q(0)
               for p, j in STATES]
    matrix = [[STEP[i][j] * factor(eta, q, i, j) if q in phases(p, j) else Q(0)
               for q, j in STATES] for p, i in STATES]
    finish = [STOP[i] if p != 1 else Q(0) for p, i in STATES]
    return initial, matrix, finish


@cache
def words(n, m):
    if n == m == 0:
        return ("",)
    out = []
    for symbol in MOVES:
        a, b = symbol != "D", symbol != "I"
        if a <= n and b <= m:
            out.extend(w + symbol for w in words(n-a, m-b))
    return tuple(out)


def dynamic_endpoint(eta, n, m):
    initial, matrix, finish = system(eta)

    @cache
    def prefix(a, b, state):
        _, move = STATES[state]
        left, right = move != "D", move != "I"
        if a < left or b < right:
            return 0
        seed = initial[state] if (a, b) == (left, right) else 0
        return seed + sum(
            prefix(a-left, b-right, previous) * matrix[previous][state]
            for previous in range(len(STATES))
        )

    return sum(prefix(n, m, j) * finish[j] for j in range(len(STATES))) + (
        EMPTY if n == m == 0 else 0)


def solve(matrix, rhs):
    rows = [row[:] + [value] for row, value in zip(matrix, rhs)]
    for i in range(len(rows)):
        pivot = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[pivot], rows[i] = rows[i], rows[pivot]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(len(rows)):
            if j != i:
                rate = rows[j][i]
                rows[j] = [a - rate * b for a, b in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def resolvent(matrix, rhs, use):
    return solve(
        [[(i == j) - weight * use(j) for j, weight in enumerate(row)]
         for i, row in enumerate(matrix)], rhs)


def marginal(eta, through):
    initial, matrix, finish = system(eta)
    total = EMPTY + sum(x * y for x, y in zip(initial, resolvent(matrix, finish, lambda _: 1)))
    coefficients = []
    previous = [Q(0)] * len(STATES)
    for n in range(through + 1):
        rhs = [t if n == 0 else sum(row[j] * previous[j] for j, (_, op) in enumerate(STATES)
                                    if op != "D")
               for t, row in zip(finish, matrix)]
        current = resolvent(matrix, rhs, lambda j: STATES[j][1] == "D")
        mass = (EMPTY if n == 0 else 0) + sum(
            a * (current[j] if op == "D" else previous[j])
            for j, (a, (_, op)) in enumerate(zip(initial, STATES))
        )
        coefficients.append(mass / total)
        previous = current
    return total, coefficients


def verify_tree(eta):
    ends = tuple(range(3))
    mass = {(n, m): dynamic_endpoint(eta, n, m) for n in ends for m in ends}
    z = sum(mass.values())
    law = {pair: value / z for pair, value in mass.items()}
    marginal_length = {n: sum(law[n, m] for m in ends) for n in ends}
    roots = [(-1, 0, 0, 0), (1, -1, 0, 0), (2, 0, -1, 0), (3, 0, 0, -1)]
    totals = [Q(0)] * len(roots)
    for lengths in product(ends, repeat=4):
        seen = []
        for j, parents in enumerate(roots):
            rooted = marginal_length[lengths[parents.index(-1)]]
            for child, parent in enumerate(parents):
                if parent != -1:
                    rooted *= law[lengths[parent], lengths[child]] / marginal_length[lengths[parent]]
            totals[j] += rooted
            seen.append(rooted)
        assert all(value == seen[0] for value in seen)
    assert totals == [1] * len(roots)
    return len(ends)**4


def verify():
    endpoints = 0
    transpositions = 0
    for eta in (Q(1), Q(2), Q(5)):
        normal, marks = marginal(eta, 3)
        if eta == 1:
            assert normal == 1
        assert marks[0] * normal == EMPTY + eta * START * STOP["D"] / (1 - STEP["D"]["D"])
        assert all(value > 0 for value in marks) and sum(marks) < 1
        for n, m in product(range(5), repeat=2):
            expected = sum(base_weight(w) * eta**count_runs(w) for w in words(n, m))
            assert expected == dynamic_endpoint(eta, n, m) == dynamic_endpoint(eta, m, n)
            endpoints += 1
            for word in words(n, m):
                other = word.translate(SWAP)
                assert count_runs(word) == count_runs(other) == count_runs(word[::-1])
                assert base_weight(word) == base_weight(other)
                transpositions += 1
    assert count_runs("IMMM") == 1 and count_runs("MIMM") == 0
    assert STEP["I"]["I"] + Q(6) * STEP["I"]["D"] == 1
    return {"endpoint_mass_comparisons": endpoints,
            "transpose_and_terminal_statistic_checks": transpositions,
            "length_marginal_resolvents": 3,
            "finite_tree_reorientation_cases": sum(verify_tree(eta) for eta in (Q(1), Q(2), Q(5)))}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
