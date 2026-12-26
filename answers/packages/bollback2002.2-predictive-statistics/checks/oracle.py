"""Exact score-size optimization and allocation bounds for synthetic inputs."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product

from finite_check import randomized_rejection


def linear_tests(law, score, alpha):
    """Enumerate vertices of the box intersected with the size equation."""
    positive = [i for i, mass in enumerate(law) if mass]
    for pivot in positive:
        rest = [i for i in positive if i != pivot]
        for bits in product(range(2), repeat=len(rest)):
            used = sum(law[i] * bit for i, bit in zip(rest, bits))
            remainder = alpha - used
            if 0 <= remainder <= law[pivot]:
                yield (sum(law[i] * bit * score[i] for i, bit in zip(rest, bits))
                       + remainder * score[pivot])


def verify_thresholds():
    levels = [Fraction(i, 12) for i in range(13)]
    for weights in product(range(3), repeat=4):
        if not sum(weights):
            continue
        law = tuple(Fraction(weight, sum(weights)) for weight in weights)
        for score in product(range(-1, 2), repeat=4):
            mass = defaultdict(Fraction)
            for value, probability in zip(score, law):
                if probability:
                    mass[value] += probability
            for alpha in levels:
                test = [randomized_rejection(mass, value, alpha) if value in mass else 0
                        for value in score]
                assert sum(p * t for p, t in zip(law, test)) == alpha
                attained_gain = sum(p * t * s for p, t, s in zip(law, test, score))
                assert attained_gain == max(linear_tests(law, score, alpha))


def verify_mismatch():
    for sizes in ((1, 2, 3), (2, 2, 3), (1, 1, 1, 3)):
        groups = tuple(group for group, size in enumerate(sizes) for _ in range(size))
        n = len(groups)
        for pooled in range(n + 1):
            histogram = Counter()
            for selected in combinations(range(n), pooled):
                counts = Counter(groups[j] for j in selected)
                means = tuple(Fraction(counts[k], size) for k, size in enumerate(sizes))
                histogram[max(means) - min(means)] += 1
            total = sum(histogram.values())
            for level in histogram:
                if level:
                    tail = Fraction(sum(freq for d, freq in histogram.items() if d >= level), total)
                    bound = min(1, sum(1 / (size * level**2) for size in sizes))
                    assert tail <= bound


if __name__ == "__main__":
    verify_thresholds()
    verify_mismatch()
    print("Exact size-constrained score and mismatch range checks passed.")
