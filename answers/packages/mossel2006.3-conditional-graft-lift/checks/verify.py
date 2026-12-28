"""Check the quartet table and finite examples of the graft inequalities."""

from decimal import Decimal, getcontext
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

getcontext().prec = 60
TOLERANCE = Decimal("1e-53")
BITS = (0, 1)
LEAVES = set(range(1, 6))
CORE_PATTERNS = tuple(product(BITS, repeat=2))
MODULE_PATTERNS = CORE_PATTERNS


def quartet(cherries, deleted):
    surviving = next(cherry for cherry in cherries if deleted not in cherry)
    opposite = LEAVES - {deleted} - set(surviving)
    return tuple(sorted((tuple(sorted(surviving)), tuple(sorted(opposite)))))


def verify_quartets():
    a = ((1, 2), (4, 5))
    b = ((1, 5), (2, 4))
    assert set(a).isdisjoint(b)
    assert all(set(first) & set(second) for first, second in product(a, b))
    assert [quartet(a, x) for x in range(1, 6)] == [
        ((2, 3), (4, 5)), ((1, 3), (4, 5)), ((1, 2), (4, 5)),
        ((1, 2), (3, 5)), ((1, 2), (3, 4)),
    ]
    assert [quartet(b, x) for x in range(1, 6)] == [
        ((2, 4), (3, 5)), ((1, 5), (3, 4)), ((1, 5), (2, 4)),
        ((1, 5), (2, 3)), ((1, 3), (2, 4)),
    ]
    assert all(quartet(a, x) != quartet(b, x) for x in LEAVES)


def decimal(value):
    return Decimal(value.numerator) / Decimal(value.denominator)


def log(value):
    return decimal(value).ln()


def kl(p, q):
    return sum(decimal(value) * log(value / q[state])
               for state, value in p.items() if value)


def likelihood(p, q):
    return sum(decimal(value) * log(q[state]) for state, value in p.items() if value)


def bsc(rate, source, target):
    return 1 - rate if source == target else rate


def downstream(rates, root, output):
    return prod(bsc(rate, root, bit) for rate, bit in zip(rates, output))


def through_stem(rate, rates, source, output):
    return sum(bsc(rate, source, root) * downstream(rates, root, output) for root in BITS)


def latent_distribution(rng):
    weights = {}
    for i in BITS:
        raw = {(x, h): rng.randrange(1, 15) for x, h in product(CORE_PATTERNS, repeat=2)}
        total = 2 * sum(raw.values())
        weights.update({(i, x, h): F(weight, total) for (x, h), weight in raw.items()})
    return weights


def joint_distribution(weights, rates, downstream_rates):
    data = {(x, y): F(0) for x, y in product(CORE_PATTERNS, MODULE_PATTERNS)}
    for (i, x, h), weight in weights.items():
        for y in MODULE_PATTERNS:
            data[x, y] += weight * through_stem(rates[i], downstream_rates, h[0], y)
    assert sum(data.values()) == 1
    return data


def conditional_quantities(data, graft):
    marginal = {x: sum(data[x, y] for y in MODULE_PATTERNS) for x in CORE_PATTERNS}
    conditional = {
        x: {y: data[x, y] / marginal[x] for y in MODULE_PATTERNS}
        for x in CORE_PATTERNS
    }
    loss = sum(decimal(marginal[x]) * kl(conditional[x], graft[x]) for x in CORE_PATTERNS)
    entropy = -sum(decimal(weight) * log(conditional[x][y]) for (x, y), weight in data.items())
    return marginal, entropy, loss


def capacity(rate):
    fair = {0: F(1, 2), 1: F(1, 2)}
    return kl({bit: bsc(rate, 0, bit) for bit in BITS}, fair)


def check_examples():
    rng = Random(31240)
    for trial in range(32):
        weights = latent_distribution(rng)
        downstream_rates = (F(1, 8), F(3, 16))
        rates = (F(trial % 9, 16), F((trial + 4) % 9, 16))
        common = {y: sum(downstream(downstream_rates, b, y) for b in BITS) / 2
                  for y in MODULE_PATTERNS}
        independent = {x: common for x in CORE_PATTERNS}
        data = joint_distribution(weights, rates, downstream_rates)
        marginal, entropy, loss = conditional_quantities(data, independent)
        assert loss <= sum(map(capacity, rates)) / 2 + TOLERANCE
        assert sum(map(capacity, rates)) <= decimal(sum((1 - 2 * p) ** 2 for p in rates)) + TOLERANCE
        fit = {x: F(1, 4) for x in CORE_PATTERNS}
        lifted = {(x, y): fit[x] * common[y] for x, y in data}
        assert abs(likelihood(data, lifted) - likelihood(marginal, fit) + entropy + loss) < TOLERANCE

        stem = F(1 + trial % 8, 16)
        anchored_data = joint_distribution(weights, (stem, stem), downstream_rates)
        anchored = {
            x: {y: through_stem(stem, downstream_rates, x[0], y) for y in MODULE_PATTERNS}
            for x in CORE_PATTERNS
        }
        _, _, tip_loss = conditional_quantities(anchored_data, anchored)
        disagreement = sum(weight for (_, x, h), weight in weights.items() if x[0] != h[0])
        expected = decimal(disagreement * (1 - 2 * stem)) * log((1 - stem) / stem)
        assert tip_loss <= expected + TOLERANCE


if __name__ == "__main__":
    verify_quartets()
    check_examples()
    print("Verified both quartet lists and 64 finite conditional-loss examples")
