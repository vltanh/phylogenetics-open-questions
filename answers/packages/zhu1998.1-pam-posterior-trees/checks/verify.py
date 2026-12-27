"""Compare the two quartet formulations and verify exact example marginals."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
import math
import random

from trees import PAIR_GROUPS, all_combinations_triangle, fit_nni, full_quartet
from trees import pair_paths, pairs, quartet_type, reduced_quartet, risk_lines, triangle


def compare(first, second):
    assert (first is None) == (second is None)
    if first is not None:
        assert first.keys() == second.keys()
        for name in first:
            assert all(math.isclose(a, b, abs_tol=1e-9) for a, b in zip(first[name], second[name]))


def sums(six):
    return tuple(six[i] + six[j] for i, j in PAIR_GROUPS)


def marginals(samples):
    result = [defaultdict(Fraction) for _ in range(6)]
    for weight, matrix in samples:
        for p, value in enumerate(matrix):
            result[p][value] += weight
    return result


def counterexample():
    def distances(*low):
        return tuple(20 if i in low else 30 for i in range(6))
    a, b = PAIR_GROUPS[:2]
    left = [(Fraction(1, 4), x) for x in
            (distances(*a), distances(b[0]), distances(b[1]), distances())]
    right = [(Fraction(1, 4), x) for x in
             (distances(*b), distances(a[0]), distances(a[1]), distances())]
    assert marginals(left) == marginals(right)
    for distribution, mode in ((left, 1), (right, 0)):
        assert all(triangle(x) and quartet_type(sums(x)) is not None for _, x in distribution)
        assert sum(w for w, x in distribution if quartet_type(sums(x)) == mode) == Fraction(1, 2)
        assert sum(w for w, x in distribution if quartet_type(sums(x)) != mode) == Fraction(1, 2)
    exact = {split: bounds for split, bounds in zip(("01|23", "02|13", "03|12", "star"),
               ([0.25, 0.5], [0.25, 0.5], [0, 0], [0, 0.5]))}
    compare(full_quartet(marginals(left)), exact)
    compare(reduced_quartet(marginals(left)), exact)


def mean_star_case():
    samples = []
    for group, length, mass in ((0, 8, "1/10"), (1, 1, "4/5"), (2, 8, "1/10")):
        samples.append((Fraction(mass), tuple(20 if i in PAIR_GROUPS[group] else 20 + length
                                              for i in range(6))))
    inputs = marginals(samples)
    means = [sum(x * p for x, p in support.items()) for support in inputs]
    assert means == [Fraction(108, 5)] * 6
    table = dict(zip(pairs(4), inputs))
    result = fit_nni(4, table)
    edges = tuple((u, v) for u, v, _ in result["edges"])
    lengths = tuple(x for _, _, x in result["edges"])
    fitted = tuple(sum(lengths[i] for i in p) for p in pair_paths(edges, pairs(4)).values())
    assert fitted == samples[1][1]
    assert quartet_type(sums(fitted)) == 1
    for j, support in enumerate(inputs):
        for x in (19, 20, Fraction(41, 2), 21, 28, 35):
            assert max(slope*x + intercept for slope, intercept in risk_lines(support)) == sum(
                p * abs(x - value) for value, p in support.items())
    assert math.isclose(result["risk"], sum(
        p * sum(abs(a-b) for a, b in zip(fitted, matrix)) for p, matrix in samples))


def verify():
    counterexample()
    mean_star_case()
    invalid_triangle = [{x: 1} for x in (2, 2, 2, 6, 6, 6)]
    assert not all_combinations_triangle(invalid_triangle)
    assert full_quartet(invalid_triangle) is None
    assert reduced_quartet(invalid_triangle)["star"] == [1, 1]
    invalid_four_point = [{x: 1} for x in (20, 20, 20, 20, 20, 30)]
    assert full_quartet(invalid_four_point) is None
    assert reduced_quartet(invalid_four_point) is None

    coherent = [six for six in product((20, 25, 30), repeat=6) if quartet_type(sums(six)) is not None]
    randomizer = random.Random(285)
    for _ in range(64):
        inputs = marginals([(Fraction(1, 5), six) for six in randomizer.sample(coherent, 5)])
        assert all_combinations_triangle(inputs)
        compare(full_quartet(inputs), reduced_quartet(inputs))
    print("Matched both LPs on 64 sets of coherent marginals.")
    print("Verified the exact split reversal, mean-star, and incompatibility cases.")


if __name__ == "__main__":
    verify()
