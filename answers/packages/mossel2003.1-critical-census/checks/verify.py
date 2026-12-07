"""Exact small-depth census and Gramian checks for the draft examples."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


def convolution(left, right):
    result = defaultdict(Fraction)
    for x, weight_x in left.items():
        for y, weight_y in right.items():
            result[tuple(i + j for i, j in zip(x, y))] += weight_x * weight_y
    return dict(result)


def census_laws(matrix, b, depth):
    dimensions = len(matrix) - 1
    zero = (0,) * dimensions
    laws = [{tuple(int(i == j) for j in range(dimensions)): Fraction(1)}
            for i in range(len(matrix))]
    for _ in range(depth):
        updated = []
        for row in matrix:
            one_child = defaultdict(Fraction)
            for probability, law in zip(row, laws):
                if probability:
                    for counts, mass in law.items():
                        one_child[counts] += probability * mass
            joint = {zero: Fraction(1)}
            for _ in range(b):
                joint = convolution(joint, one_child)
            updated.append(joint)
        laws = updated
    return laws


def iid_covariance(probabilities):
    return tuple(tuple(int(i == j) * p - p * q
                       for j, q in enumerate(probabilities))
                 for i, p in enumerate(probabilities))


def mat_vec(matrix, vector):
    return tuple(sum(x * y for x, y in zip(row, vector)) for row in matrix)


def mat_mul(left, right):
    return tuple(tuple(sum(x * y for x, y in zip(row, col)) for col in zip(*right))
                 for row in left)


def mat_add(left, right):
    return tuple(tuple(x + y for x, y in zip(row, other)) for row, other in zip(left, right))


def mat_scale(factor, matrix):
    return tuple(tuple(factor * x for x in row) for row in matrix)


def identity(dimensions):
    return tuple(tuple(int(i == j) for j in range(dimensions)) for i in range(dimensions))


def powers(matrix, max_power):
    result = [identity(len(matrix))]
    for _ in range(max_power):
        result.append(mat_mul(result[-1], matrix))
    return result


def gramian(powers_a, noise, h):
    total = mat_scale(0, noise)
    for a in powers_a[:h]:
        total = mat_add(total, mat_mul(mat_mul(a, noise), tuple(zip(*a))))
    return total


def mean_covariance(law):
    coordinates = len(next(iter(law)))
    mean = tuple(sum(mass * x[i] for x, mass in law.items()) for i in range(coordinates))
    cov = tuple(tuple(sum(mass * (x[i] - mean[i]) * (x[j] - mean[j])
                          for x, mass in law.items())
                      for j in range(coordinates)) for i in range(coordinates))
    return mean, cov


def total_variation(left, right):
    return sum(abs(left.get(x, 0) - right.get(x, 0))
               for x in left.keys() | right.keys()) / 2


def examples():
    jordan_u = (1, -1, 0)
    jordan_v = (1, 1, -2)
    jordan = tuple(tuple(Fraction(1, 6) + Fraction(i == j, 2) +
                         Fraction(jordan_u[i] * jordan_v[j], 24)
                         for j in range(3)) for i in range(3))
    rotation = tuple(tuple(Fraction(1, 6) + Fraction((i + 1) % 3 == j, 2)
                           for j in range(3)) for i in range(3))
    sparse = ((Fraction(1, 2), Fraction(1, 2), 0),
              (0, 0, 1),
              (Fraction(1, 2), Fraction(1, 2), 0))
    return {"positive_jordan": jordan, "positive_complex": rotation, "sparse_lattice": sparse}


def check_spectrum(name, a):
    eye = identity(2)
    if name == "positive_jordan":
        difference = mat_add(a, mat_scale(-1, eye))
        assert difference != mat_scale(0, eye)
        assert mat_mul(difference, difference) == mat_scale(0, eye)
    elif name == "positive_complex":
        assert mat_add(mat_add(mat_mul(a, a), a), eye) == mat_scale(0, a)
        assert a[0][0] + a[1][1] == -1
    else:
        assert mat_mul(a, a) == mat_scale(-1, a)
        assert a[0][0] + a[1][1] == -1


def is_positive_semidefinite(matrix):
    (a, b), (c, d) = matrix
    return b == c and a >= 0 and d >= 0 and a * d >= b * c


def check_channel(name, matrix):
    # All examples are doubly stochastic with three states and branching four.
    b = 4
    pi = Fraction(1, 3)
    assert all(sum(row) == 1 for row in matrix)
    assert all(sum(col) == 1 for col in zip(*matrix))
    a = tuple(tuple(2 * (matrix[j][i] - matrix[2][i])
                    for j in range(2)) for i in range(2))
    check_spectrum(name, a)
    all_powers = powers(a, 250)
    noise = mat_scale(0, a)
    for row in matrix:
        noise = mat_add(noise, mat_scale(pi, iid_covariance(row[:2])))
    if name == "sparse_lattice":
        assert noise[0][0] * noise[1][1] == noise[0][1] ** 2

    statistics = {}
    for depth in range(1, 4):
        laws = census_laws(matrix, b, depth)
        assert all(sum(law.values()) == 1 for law in laws)
        cov_average = mat_scale(0, noise)
        for i, law in enumerate(laws):
            mean, cov = mean_covariance(law)
            expected_root = tuple(int(i == j) - pi for j in range(2))
            centered_mean = tuple((x - b**depth * pi) / (2**depth) for x in mean)
            assert centered_mean == mat_vec(all_powers[depth], expected_root)
            cov_average = mat_add(cov_average, mat_scale(pi / (b**depth), cov))
        assert cov_average == gramian(all_powers, noise, depth)
        if name == "sparse_lattice" and depth == 3:
            total = b**depth
            expected = {(i, j) for i in range(total + 1) for j in range(total - i + 1)
                        if (i + j) % b == 0}
            assert all(set(law) == expected for law in laws)
        distance = max(total_variation(law, other) for law, other in combinations(laws, 2))
        statistics[str(depth)] = {
            "root_support_sizes": [len(law) for law in laws],
            "largest_root_tv": round(float(distance), 10),
        }

    comparisons = 0
    for h in [8, 16, 40, 80, 160]:
        g = gramian(all_powers, noise, h)
        assert g[0][0] * g[1][1] > g[0][1] ** 2
        for j in range(h // 2 + 1):
            a_late = all_powers[h + j]
            late_gram = mat_mul(a_late, tuple(zip(*a_late)))
            assert is_positive_semidefinite(mat_add(mat_scale(Fraction(64, h), g),
                                                    mat_scale(-1, late_gram)))
            comparisons += 1
    return {"depth_results": statistics, "exact_late_power_checks": comparisons}


def check_reducible():
    matrix = ((Fraction(1, 2), Fraction(1, 2)), (0, 1))
    probability_zero = Fraction(0)
    witness = Fraction(1, 4)
    assert ((1 + witness) / 2) ** 4 < witness
    values = []
    for depth in range(4):
        first, second = census_laws(matrix, 4, depth)
        assert second == {(0,): 1}
        assert total_variation(first, second) == 1 - probability_zero
        values.append(round(float(1 - probability_zero), 10))
        probability_zero = ((1 + probability_zero) / 2) ** 4
    return {"tv_first_four_depths": values, "limit_lower_bound": "3/4"}


def check():
    return {
        "critical_examples": {name: check_channel(name, matrix)
                              for name, matrix in examples().items()},
        "reducible_example": check_reducible(),
    }


if __name__ == "__main__":
    result = check()
    expected = json.loads(Path(__file__).with_name("results.json").read_text())
    assert result == expected
    print(json.dumps(result, indent=2))
