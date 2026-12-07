"""Exact marked-erasure certificates and finite stochastic postprocessings."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def tv(a, b):
    return sum((abs(F(x)-F(y)) for x, y in zip(a, b, strict=True)), F(0)) / 2


def stochastic_rows(rows):
    matrix = tuple(tuple(F(value) for value in row) for row in rows)
    if not matrix or not matrix[0] or any(len(row) != len(matrix[0]) for row in matrix):
        raise ValueError("A channel must have nonempty rectangular rows")
    if any(min(row) < 0 or sum(row) != 1 for row in matrix):
        raise ValueError("Every channel row must be nonnegative and sum to one")
    return matrix


def retention(rows):
    return 1 - sum(min(values) for values in zip(*stochastic_rows(rows)))


def erasure_garbling(rows, s):
    rows = stochastic_rows(rows)
    s = F(s)
    common = tuple(min(values) for values in zip(*rows))
    overlap = sum(common)
    if not 0 <= s <= 1 or s < 1 - overlap:
        raise ValueError("Retention must be in [0, 1] and at least the complementary Doeblin coefficient")
    erased = tuple(x / overlap for x in common) if overlap else rows[0]
    retained = tuple(
        tuple((x-(1-s)*y)/s for x, y in zip(row, erased))
        for row in rows
    ) if s else tuple(erased for _ in rows)
    for x, row in enumerate(rows):
        assert all(w >= 0 for w in retained[x]) and sum(retained[x]) == 1
        assert tuple(s*a+(1-s)*b for a, b in zip(retained[x], erased)) == row
    return erased, retained


def check_product():
    rows = (
        (F(1, 3), F(1, 6), F(1, 2)),
        (F(1, 6), F(1, 6), F(2, 3)),
        (F(1, 6), F(1, 3), F(1, 2)),
    )
    s = F(1, 3)
    assert retention(rows) == F(1, 6)
    erased, retained = erasure_garbling(rows, s)
    # Two coordinates deliberately have correlated inputs.
    joint = {(0, 1): F(1, 2), (1, 2): F(1, 3), (2, 0): F(1, 6)}
    for outputs in product(range(3), repeat=2):
        expected = sum(p * rows[a][outputs[0]] * rows[b][outputs[1]]
                       for (a, b), p in joint.items())
        simulated = F(0)
        for (a, b), p in joint.items():
            for keep_i, keep_j in product((False, True), repeat=2):
                wi = s if keep_i else 1-s
                wj = s if keep_j else 1-s
                first = retained[a] if keep_i else erased
                second = retained[b] if keep_j else erased
                simulated += p * wi * wj * first[outputs[0]] * second[outputs[1]]
        assert expected == simulated


def round_binary(x, denominator):
    scaled = denominator*x
    lower = scaled.__floor__()
    fraction = scaled-lower
    return [(F(lower, denominator), 1-fraction)] + (
        [(F(lower+1, denominator), fraction)] if fraction else []
    )


def hard_constraint_step(law, denominator):
    prior = F(2, 3)
    out = defaultdict(F)
    for a, b in product(law, repeat=2):
        likelihood0 = (F(3, 2)-F(3, 4)*a)*(F(3, 2)-F(3, 4)*b)
        likelihood1 = F(9, 4)*a*b
        z = prior*likelihood0+(1-prior)*likelihood1
        point = prior*likelihood0/z
        for rounded, weight in round_binary(point, denominator):
            out[rounded] += weight * z * law[a] * law[b]
    assert sum(out.values()) == 1
    assert sum(p*x for x, p in out.items()) == prior
    return out


def check_hard_constraint():
    prior = F(2, 3)
    law = {F(0): 1-prior, F(1): prior}
    for _ in range(5):
        law = hard_constraint_step(law, 6)
    cost = sum(weight*(1-min(point/prior, (1-point)/(1-prior))) for point, weight in law.items())
    rows = (
        tuple(weight*point/prior for point, weight in law.items()),
        tuple(weight*(1-point)/(1-prior) for point, weight in law.items()),
    )
    assert retention(rows) == cost == tv(*rows)
    assert F(168, 1000) < cost < F(17, 100)
    s = F(1, 5)
    erasure_garbling(rows, s)
    assert s/2+F(33, 16)*s*s == F(73, 80)*s


if __name__ == "__main__":
    check_product()
    check_hard_constraint()
    print("Checked exact independent-erasure garbling on correlated cutset spins")
    print("Verified the depth-five hard-constraint survey and retention 1/5")
