"""Exact checks of the matrix identities and constructive rate recovery."""

import random
from fractions import Fraction as F
from itertools import permutations, product

from rates import cube_matrix, recover, square


def check(rates, order, base):
    states = list(product((0, 1), repeat=len(rates)))
    states = [states[i] for i in order]
    matrix = cube_matrix(rates, states)
    squared = square(matrix)
    assert squared == cube_matrix([2 * p * (1 - p) for p in rates], states)
    result = recover(matrix, base)
    assert sorted(result["rates"]) == sorted(rates)
    assert result["dimension"] == len(rates)
    assert result["exact_reconstruction"]
    coordinate_indices = []
    for neighbor in result["neighbors"]:
        differences = [
            i for i in range(len(rates)) if states[base][i] != states[neighbor][i]
        ]
        assert len(differences) == 1
        coordinate_indices.append(differences[0])
    for y, coordinates in enumerate(result["coordinates"]):
        assert coordinates == tuple(
            states[base][i] ^ states[y][i] for i in coordinate_indices
        )
    for x in range(len(states)):
        for y in range(len(states)):
            for z in range(len(states)):
                lhs = squared[x][z] * squared[z][y]
                rhs = squared[x][x] * squared[x][y]
                between = all(
                    a != b or c == a for a, b, c in zip(states[x], states[y], states[z])
                )
                assert lhs <= rhs
                assert (lhs == rhs) == between


def main():
    rng = random.Random(20261129)
    cases = 0
    for rates in [
        (),
        (F(1, 3),),
        (F(2, 3),),
        (F(1, 4), F(3, 4)),
        (F(2, 5), F(2, 5)),
        (F(499, 1000), F(501, 1000)),
    ]:
        for order in permutations(range(2 ** len(rates))):
            check(rates, order, cases % len(order))
            cases += 1
    pool = [F(1, 7), F(1, 3), F(2, 5), F(3, 5), F(2, 3), F(6, 7)]
    for dimension in (3, 4, 5):
        for _ in range(3):
            rates = tuple(rng.choice(pool) for _ in range(dimension))
            order = list(range(2**dimension))
            rng.shuffle(order)
            check(rates, order, rng.randrange(len(order)))
            cases += 1

    states = list(product((0, 1), repeat=2))
    shear = lambda x: (x[0], x[0] ^ x[1])
    frozen = (F(1), F(0))
    flipping = (F(1), F(1))
    assert cube_matrix(frozen, states) == cube_matrix(
        flipping, list(map(shear, states))
    )
    assert sorted(frozen) != sorted(flipping)
    assert all(shear(shear(x)) == x for x in states)

    half_cases = 0
    for rates in [
        (F(1, 2),),
        (F(1, 2), F(1, 3)),
        (F(3, 4), F(1, 2), F(1, 2)),
        (F(1, 2), F(1, 2), F(1, 2)),
        (F(1, 2), F(1, 7), F(1, 2), F(6, 7), F(1, 2)),
    ]:
        for _ in range(5):
            states = list(product((0, 1), repeat=len(rates)))
            rng.shuffle(states)
            matrix = cube_matrix(rates, states)
            result = recover(matrix, rng.randrange(len(states)))
            assert sorted(result["rates"]) == sorted(rates)
            half_count = rates.count(F(1, 2))
            assert result["half_dimension"] == half_count
            assert result["half_class_size"] == 2**half_count
            assert result["exact_reconstruction"]
            nonhalf = [i for i, p in enumerate(rates) if p != F(1, 2)]
            for x in range(len(states)):
                for y in range(len(states)):
                    assert (matrix[x] == matrix[y]) == all(
                        states[x][i] == states[y][i] for i in nonhalf
                    )
            for group in result["row_classes"]:
                assert len(group) == 2**half_count
            quotient = [
                [
                    sum(matrix[group[0]][y] for y in target)
                    for target in result["row_classes"]
                ]
                for group in result["row_classes"]
            ]
            expected = cube_matrix(
                [rates[i] for i in nonhalf],
                [
                    tuple(states[group[0]][i] for i in nonhalf)
                    for group in result["row_classes"]
                ],
            )
            assert quotient == expected
            half_cases += 1

    rejected = 0
    for rates in [frozen, flipping]:
        try:
            recover(cube_matrix(rates))
        except ValueError:
            rejected += 1
        else:
            raise AssertionError("out-of-scope input unexpectedly accepted")
    print(
        f"{cases} exact cube-recovery cases passed, including all small-state permutations."
    )
    print(
        f"{half_cases} half-rate quotient cases passed. All interval/row-class identities passed."
    )
    print(f"boundary conjugacy verified. {rejected} endpoint exclusions rejected")


if __name__ == "__main__":
    main()
