"""Exact verification for labelled triples, observed rows and latent rate classes."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import factorial, prod


def pattern(a, b, c):
    return {
        (True, True, True): 0,
        (True, False, False): 1,
        (False, True, False): 2,
        (False, False, True): 3,
        (False, False, False): 4,
    }[(a == b, a == c, b == c)]


def pattern_mass(alphabet, stay):
    def transition(x, y):
        return stay if x == y else (1 - stay) / (len(alphabet) - 1)

    mass = [Fraction(0) for _ in range(5)]
    for root, a, b, c in product(alphabet, repeat=4):
        mass[pattern(a, b, c)] += (
            transition(root, a) * transition(root, b) * transition(root, c)
            / len(alphabet)
        )
    assert sum(mass) == 1
    return mass


def histogram(sample):
    counts = Counter(sample)
    return tuple(counts[i] for i in range(5))


def multinomial(mass, counts):
    return (
        factorial(sum(counts)) // prod(factorial(c) for c in counts)
        * prod(p ** c for p, c in zip(mass, counts))
    )


def verify():
    for alphabet in (range(2), range(3), range(4)):
        cold = pattern_mass(alphabet, Fraction(1))
        hot = pattern_mass(alphabet, Fraction(2, 3))
        assert cold == [1, 0, 0, 0, 0]
        assert (hot[4] == 0) == (len(alphabet) == 2)
        observed = defaultdict(Fraction)
        latent = defaultdict(Fraction)
        weight = [Fraction(1, 3), Fraction(2, 3)]
        masses = [cold, hot]
        mixture = [sum(w * p for w, p in zip(weight, labels)) for labels in zip(*masses)]
        for sample in product(range(5), repeat=4):
            observed[histogram(sample[:2]), histogram(sample[2:])] += prod(
                masses[i // 2][cell] for i, cell in enumerate(sample)
            )
            for classes in product(range(2), repeat=4):
                latent[histogram(sample)] += prod(
                    weight[g] * masses[g][cell] for g, cell in zip(classes, sample)
                )
        assert sum(observed.values()) == sum(latent.values()) == 1
        for (first, second), probability in observed.items():
            assert probability == multinomial(cold, first) * multinomial(hot, second)
        for counts, probability in latent.items():
            assert probability == multinomial(mixture, counts)
    print("Exact labelled-triple, observed-class and latent-class masses agree.")


if __name__ == "__main__":
    verify()
