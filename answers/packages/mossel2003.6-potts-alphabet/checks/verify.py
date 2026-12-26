"""Exact reset comparisons and finite Potts reconstruction certificates."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
from pathlib import Path


def potts(size, eigenvalue):
    return tuple(tuple(eigenvalue * int(i == j) + (1 - eigenvalue) / size
                       for j in range(size)) for i in range(size))


def reset_distribution(q, Q, smaller, larger):
    blocks = tuple(i % q for i in range(Q))
    weights = [Fraction(blocks.count(j), Q) for j in range(q)]
    retain = smaller / larger
    residual = [(1 - smaller) / q - retain * (1 - larger) * p for p in weights]
    if not 0 <= retain <= 1 or min(residual) < 0:
        return None
    reset = tuple(x / (1 - retain) for x in residual) if retain < 1 else None
    if reset is not None:
        assert sum(reset) == 1
    return blocks, retain, reset


def mix(weighted_laws):
    result = defaultdict(Fraction)
    for coefficient, law in weighted_laws:
        if coefficient:
            for value, mass in law.items():
                result[value] += coefficient * mass
    return dict(result)


def concatenate(left, right):
    result = defaultdict(Fraction)
    for a, mass_a in left.items():
        for b, mass_b in right.items():
            result[a + b] += mass_a * mass_b
    return dict(result)


def combine_children(laws):
    combined = {(): Fraction(1)}
    for law in laws:
        combined = concatenate(combined, law)
    return combined


def boundary_laws(matrix, b, depth):
    size = len(matrix)
    at_depth = [{(i,): Fraction(1)} for i in range(size)]
    for _ in range(depth):
        update = []
        for row in matrix:
            child = mix(zip(row, at_depth))
            update.append(combine_children([child] * b))
        at_depth = update
    return at_depth


def check_reset_kernel():
    q, Q, b, depth = 2, 3, 2, 2
    checks = 0
    for smaller, larger in [(Fraction(1, 4), Fraction(4, 13)),
                            (-Fraction(1, 4), -Fraction(4, 11))]:
        labels, retain, reset = reset_distribution(q, Q, smaller, larger)
        small = potts(q, smaller)
        large = potts(Q, larger)

        @lru_cache(maxsize=None)
        def fresh(height):
            return mix(zip(reset, boundary_laws(small, b, height)))

        @lru_cache(maxsize=None)
        def transform(boundary, height):
            if height == 0:
                return {(labels[boundary[0]],): Fraction(1)}
            width = b ** (height - 1)
            child_laws = []
            for j in range(b):
                piece = boundary[j * width:(j + 1) * width]
                child_laws.append(mix([(retain, transform(piece, height - 1)),
                                       (1 - retain, fresh(height - 1))]))
            return combine_children(child_laws)

        target = boundary_laws(small, b, depth)
        for root, law in enumerate(boundary_laws(large, b, depth)):
            assert mix((weight, transform(colors, depth)) for colors, weight in law.items()) == target[labels[root]]
            checks += 1
    return checks


def check_inequalities():
    grids = 0
    strict_comparisons = 0
    for q in range(2, 9):
        for Q in range(q + 1, 16):
            c = Fraction(q * ((Q + q - 1) // q), Q)
            for larger in [-Fraction(1, Q - 1), -Fraction(1, 2 * (Q - 1)),
                           Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)]:
                for fraction in [Fraction(1, 5), Fraction(1, 2), Fraction(4, 5), Fraction(1)]:
                    smaller = larger * fraction
                    condition = abs(larger) >= c * abs(smaller) / (1 + (c - 1) * smaller)
                    assert (reset_distribution(q, Q, smaller, larger) is not None) == condition
                    grids += 1
            if Q % q:
                for smaller in map(Fraction, ["1/10", "1/4", "2/3"]):
                    adjusted = c * smaller / (1 + (c - 1) * smaller)
                    rounded = 1 - (1 - smaller) / c
                    assert smaller < adjusted < rounded
                    strict_comparisons += 1
    return grids, strict_comparisons


def check_one_level():
    comparisons = 0
    for q in range(2, 8):
        for Q in range(q + 1, 13):
            extra_probability = Fraction(Q - q, q * (Q - 2))
            transform = []
            for i in range(Q):
                if i < 2:
                    transform.append([Fraction(int(i == j)) for j in range(q)])
                else:
                    row = [extra_probability, extra_probability]
                    if q > 2:
                        row.extend([(1 - 2 * extra_probability) / (q - 2)] * (q - 2))
                    transform.append(row)
            for eigenvalue in [-Fraction(1, Q - 1), Fraction(0), Fraction(3, 5), Fraction(1)]:
                smaller, larger = potts(q, eigenvalue), potts(Q, eigenvalue)
                for root in [0, 1]:
                    mapped = tuple(sum(larger[root][i] * transform[i][j] for i in range(Q))
                                   for j in range(q))
                    assert mapped == smaller[root]
                    comparisons += 1
    return comparisons


def polynomial_product(left, right, threshold):
    """Convolve, merging all coefficients at or above threshold."""
    result = [Fraction(0)] * (threshold + 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            result[min(i + j, threshold)] += x * y
    return result


def flag_probabilities(b, eigenvalue, p, height, threshold, a, c):
    polys = [[1 - c, c], [1 - a, a]]
    for _ in range(height):
        updated = []
        for root in [0, 1]:
            child_one = root * eigenvalue + (1 - eigenvalue) * p
            mixture = [(1 - child_one) * x + child_one * y
                       for x, y in zip(polys[0], polys[1])]
            current = [Fraction(1)]
            for _ in range(b):
                current = polynomial_product(current, mixture, threshold)
            updated.append(current)
        polys = updated
    return tuple(poly[threshold] for poly in polys)


def check_flag_recursion():
    comparisons = 0
    for p in map(Fraction, [0, "1/3", "1/2"]):
        eigenvalue = Fraction(3, 5)
        K = ((1 - (1 - eigenvalue) * p, (1 - eigenvalue) * p),
             ((1 - eigenvalue) * (1 - p), eigenvalue + (1 - eigenvalue) * p))
        a, c = Fraction(3, 4), Fraction(1, 8)
        for depth in [1, 2]:
            laws = boundary_laws(K, 2, depth)
            for threshold in range(1, 2**depth + 1):
                values = flag_probabilities(2, eigenvalue, p, depth, threshold, a, c)
                for root, law in enumerate(laws):
                    direct = Fraction(0)
                    for colors, weight in law.items():
                        for flags in product([False, True], repeat=len(colors)):
                            if sum(flags) < threshold:
                                continue
                            probability = weight
                            for color, flag in zip(colors, flags):
                                r = a if color else c
                                probability *= r if flag else 1 - r
                            direct += probability
                    assert direct == values[root]
                    comparisons += 1
    return comparisons


def certify(b, eigenvalue, q, height, threshold, a, c):
    true = flag_probabilities(b, eigenvalue, Fraction(0), height, threshold, a, 0)[1]
    false = flag_probabilities(b, eigenvalue, Fraction(1, q), height, threshold, 1, c)[0]
    return true, false


def check():
    grids, strict = check_inequalities()
    a, c = Fraction(11, 20), Fraction(49, 20000)
    true, false = certify(64, Fraction(1, 9), 141, 1, 4, a, c)
    assert true > Fraction(5547, 10000) > a
    assert false < Fraction(2442, 10**6) < c
    assert a - c == Fraction(10951, 20000)
    _, false_at_140 = certify(64, Fraction(1, 9), 140, 1, 4, a, c)
    assert false_at_140 > c
    return {
        "depth_two_boundary_reset_comparisons": check_reset_kernel(),
        "signed_transfer_criterion_checks": grids,
        "strict_improvement_over_divisible_roundup_checks": strict,
        "fixed_eigenvalue_one_level_checks": check_one_level(),
        "flag_recursion_checks": check_flag_recursion(),
        "degree_64_certificate": {
            "certified_alphabet_cutoff": 141,
            "true_rate": float(true),
            "false_rate": float(false),
            "advantage_lower_bound": str(a - c),
        },
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", nargs=7,
                        metavar=("B", "LAMBDA", "Q", "HEIGHT", "THRESHOLD", "TRUE", "FALSE"))
    args = parser.parse_args()
    if args.certificate:
        b, eigenvalue, q, height, threshold, a, c = map(Fraction, args.certificate)
        if not (all(x.denominator == 1 for x in (b, q, height, threshold)) and
                b >= 2 and q >= 2 and height >= 1 and 1 <= threshold <= b**height and
                0 < eigenvalue < 1 and 0 <= c < a <= 1):
            parser.error("invalid branching, alphabet, height, threshold, eigenvalue, or rates")
        true, false = certify(int(b), eigenvalue, int(q), int(height), int(threshold), a, c)
        valid = true >= a and false <= c
        print(json.dumps({"certified": valid,
                          "true_rate": float(true), "false_rate": float(false),
                          "advantage_lower_bound": str(a - c) if valid else None}, indent=2))
    else:
        result = check()
        expected = json.loads(Path(__file__).with_name("results.json").read_text())
        assert result == expected
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
