"""Exercise the field coupling, calibrated reversal and whole-tree reset law."""

from fractions import Fraction as Q
from itertools import permutations, product
from math import exp


def check_paths():
    def cost(rates, steps):
        return sum(rates[:steps])
    for field in product((0, 1, 3), repeat=6):
        a, b, root = field[:2], field[2:4], field[4:] * 2
        for u, v, t in product(range(3), repeat=3):
            late = sum(a) + sum(b) + cost(root, u) + cost(root, u + v)
            assert cost(a, t) + sum(b) + cost(root, v) <= late
            assert cost(b, t) + sum(a) + cost(root, v) <= late
            assert cost(a, t) + cost(b, t) <= late
            early = cost(a, t) + cost(root, v)
            assert early <= sum(a) + cost(b, t) + cost(root, v)
            assert early <= late


def check_reset():
    # The path of a five-leaf caterpillar separates its two cherry edges.
    taxa = "abcde"
    scores = dict.fromkeys("bcd", Q(0))
    for assignment in permutations(taxa):
        left, right = set(assignment[:2]), set(assignment[-2:])
        both = [pair for pair in (left, right) if "e" not in pair]
        pair = both[0]
        side = pair if "a" in pair else set("abcd") - pair
        partner, = side - {"a"}
        failures = [Q(1, 5) if block == left else Q(1, 3) for block in both]
        survival = Q(1)
        for miss in failures:
            survival *= miss
        scores[partner] += (1 - survival) * Q(1, 2) ** (6 - len(both))
    assert len(set(scores.values())) == 1 and scores["b"] > 0


def check_reversal():
    for power in range(4, 31):
        f = Q(1, 2 ** power)
        r = 1 + f / (2 * (1-f))
        assert (1-f)*r + f/2 == 1
        assert (1-f)*(r-1)**2 + f/4 == f/(4*(1-f)) < f/2
        support = [0.0] * 3
        hybrid = [0.0] * 3
        for prob, rate, quality in [(1-f, r, 1), (f, Q(1, 2), 0)]:
            k = 1 + 2*rate
            z = exp(-k*f)
            d = z/(k*(k+2))
            for j in range(3):
                s = exp(-f)/3 + (j == 0)*(1-exp(-f))
                w = exp(-4*rate)*(d + (j == 0)*(1-z)/(k*k))
                for i, bias in enumerate([0, Q(2, 3), Q(1, 3)]):
                    chance = quality*(i == j) + (1-quality)*bias
                    support[i] += prob*s*chance**2
                    hybrid[i] += prob*w*chance**2
        assert support[0] > max(support[1:])
        assert hybrid[1] > max(hybrid[0], hybrid[2])


if __name__ == "__main__":
    check_paths()
    check_reset()
    check_reversal()
    print("Field paths, relabeling and low-variance score tests passed.")
