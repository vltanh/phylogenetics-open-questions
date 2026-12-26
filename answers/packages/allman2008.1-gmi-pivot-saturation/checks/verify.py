"""Verify the four-term identity symbolically and test the exact reconstruction."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations
from random import Random

from complete import assignments, complete


def add(*polys):
    out = defaultdict(int)
    for p in polys:
        for monomial, coefficient in p.items():
            out[monomial] += coefficient
    return {m: v for m, v in out.items() if v}


def neg(poly):
    return {m: -v for m, v in poly.items()}


def multiply(p, q):
    out = defaultdict(int)
    for a, x in p.items():
        for b, y in q.items():
            out[tuple(sorted(a + b))] += x * y
    return {m: v for m, v in out.items() if v}


def variable(x):
    return {(x,): 1}


def determinant(matrix):
    n = len(matrix)
    terms = []
    for order in permutations(range(n)):
        parity = sum(order[a] > order[b] for a, b in combinations(range(n), 2))
        term = {(): (-1) ** parity}
        for i, j in enumerate(order):
            term = multiply(term, variable(matrix[i][j]))
        terms.append(term)
    return add(*terms)


def matrix(rows, cols):
    return [[r | c for c in cols] for r in rows]


def coefficients(rows, cols, addrow):
    r0, r1 = rows
    c0, c1 = cols
    left = add(multiply(variable(addrow | c0), variable(r1 | c1)),
               neg(multiply(variable(addrow | c1), variable(r1 | c0))))
    right = add(multiply(variable(addrow | c1), variable(r0 | c0)),
                neg(multiply(variable(addrow | c0), variable(r0 | c1))))
    return (left, right)


def choose_single_hole(n, side, s, rng):
    full = (1 << n) - 1
    masks = (side, full ^ side)
    r, c = tuple(mask if s else 0 for mask in masks)
    while True:
        rows, cols = (rng.sample([x for x in assignments(mask) if x != last], 2)
                      for mask, last in zip(masks, (r, c), strict=True))
        other_hole = 0 if s else full
        if all(cell != other_hole for row in matrix((*rows, r), (*cols, c)) for cell in row):
            return rows, cols, r, c


def cert_identity(n, a, b, s, rng):
    full = (1 << n) - 1
    r_a, c_a, a0, acol = choose_single_hole(n, a, s, rng)
    r_b, c_b, b0, bcol = choose_single_hole(n, b, s, rng)
    c0 = (full ^ (a | b)) if s else 0
    da, db = determinant(matrix(r_a, c_a)), determinant(matrix(r_b, c_b))
    hole = full if s else 0

    def read_numerator(rows, cols, r, c, d):
        relation = determinant(matrix((*rows, r), (*cols, c)))
        return add(multiply(d, variable(hole)), neg(relation))

    na = read_numerator(r_a, c_a, a0, acol, da)
    nb = read_numerator(r_b, c_b, b0, bcol, db)
    assert all(0 not in term and full not in term for poly in (da, db, na, nb) for term in poly)

    def observed_minors(rows, cols, fixed_r, extra_cols):
        result = []
        for col in extra_cols:
            m = matrix((*rows, fixed_r), (*cols, col))
            assert all(cell not in (0, full) for row in m for cell in row)
            result.append(determinant(m))
        return result

    g = observed_minors(r_b, c_b, b0, [a_i | c0 for a_i in r_a])
    h = observed_minors(r_a, c_a, a0, [b_j | c0 for b_j in r_b])
    u, v = coefficients(r_a, c_a, a0), coefficients(r_b, c_b, b0)
    left = add(multiply(db, na), neg(multiply(da, nb)))
    right = add(*(multiply(i, j) for i, j in zip(u, g, strict=True)),
                *(neg(multiply(i, j)) for i, j in zip(v, h, strict=True)))
    assert left == right


def verify_symbolic():
    rng = Random(42001)
    count = 0
    for n in range(5, 9):
        for _ in range(40):
            leaves = list(range(n))
            rng.shuffle(leaves)
            boundary = rng.randrange(2, n - 2)
            a = sum(1 << x for x in leaves[:boundary])
            b = sum(1 << x for x in leaves[boundary:-1])
            for s in (0, 1):
                cert_identity(n, a, b, s, rng)
                count += 1
    print(f"Verified {count} symbolic cross-edge identities over the integers.")


def verify_reconstruction():
    shapes = ((4, (3,)), (5, (3, 24)), (6, (3, 12, 48)),
              (6, (3, 7, 48)), (7, (3, 12, 48, 112)),
              (8, (3, 12, 48, 192, 15)))
    count = 0
    for n, family in shapes:
        full = (1 << n) - 1
        for scale in range(1, 9):
            data = {i: Q(scale, 3) + Q(5 ** i, 2) for i in range(1, full)}
            answer = complete(n, family, data)
            assert answer["status"] == "completed"
            assert tuple(map(Q, answer["constants"])) == (Q(scale, 3) + Q(1, 2),
                                                          Q(scale, 3) + Q(5 ** full, 2))
            count += 1

            wrong = dict(data)
            wrong[1] += 1
            witness = complete(n, family, wrong)
            assert witness["status"] == "violated_minor"
            value = sum((-1) ** sum(order[a] > order[b] for a, b in combinations(range(3), 2))
                        * wrong[witness["rows"][0] | witness["columns"][order[0]]]
                        * wrong[witness["rows"][1] | witness["columns"][order[1]]]
                        * wrong[witness["rows"][2] | witness["columns"][order[2]]]
                        for order in permutations(range(3)))
            assert Q(witness["determinant"]) == value != 0
            count += 1
        assert complete(n, family, {i: Q(1) for i in range(1, full)})["status"] == "degenerate"
        count += 1
    print(f"Verified {count} exact completion, obstruction and degenerate cases.")


if __name__ == "__main__":
    verify_symbolic()
    verify_reconstruction()
