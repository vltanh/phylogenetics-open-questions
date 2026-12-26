"""Exact null scores and finite-sample calibration for Yule-Harding tree shapes."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb


def daughters(cutoff):
    return tuple((i, total - i) for total in range(2, cutoff + 1)
                 for i in range(1, total // 2 + 1))


def clades(cutoff):
    return tuple(range(2, cutoff + 1))


def toll(features, i, j):
    pair = tuple(sorted((i, j)))
    return tuple(int(key == pair or key == i + j) for key in features)


def tree_profile(tree, features):
    """A shape is a binary pair. A leaf is any integer, string or null."""
    stack, values = [(tree, False)], []
    while stack:
        node, seen = stack.pop()
        if isinstance(node, (tuple, list)):
            if len(node) != 2:
                raise ValueError("each internal node needs exactly two daughter trees")
            if not seen:
                stack.extend(((node, True), (node[1], False), (node[0], False)))
                continue
            i, a = values.pop()
            j, b = values.pop()
            count = tuple(x + y + z for x, y, z in zip(a, b, toll(features, i, j)))
            values.append((i + j, count))
        elif node is None or type(node) in (str, int):
            values.append((1, (0,) * len(features)))
        else:
            raise ValueError("leaves must be strings, integers or null")
    return values.pop()


def exact_law(n, features):
    """Return profile weights whose total is (n-1)!, including plane multiplicity."""
    if n < 1:
        raise ValueError("at least one leaf is required")
    zero = (0,) * len(features)
    weights = [None, Counter({zero: 1})]
    for size in range(2, n + 1):
        current = Counter()
        for i in range(1, size):
            j = size - i
            shift = toll(features, i, j)
            interleavings = comb(size - 2, i - 1)
            for (a, mass_a), (b, mass_b) in product(weights[i].items(), weights[j].items()):
                count = tuple(x + y + z for x, y, z in zip(a, b, shift))
                current[count] += interleavings * mass_a * mass_b
        weights.append(current)
    return weights[n]


def moments_from_law(weights):
    mass = sum(weights.values())
    d = len(next(iter(weights)))
    mean = [Fraction(sum(w * x[k] for x, w in weights.items()), mass) for k in range(d)]
    cov = [[Fraction(sum(w * x[k] * x[l] for x, w in weights.items()), mass)
            - mean[k] * mean[l] for l in range(d)] for k in range(d)]
    return mean, cov


def moments_from_splits(n, features):
    """Exact first and second moments, skipping full support enumeration."""
    if n < 1:
        raise ValueError("at least one leaf is required")
    d = len(features)
    means = [None, [Fraction(0)] * d]
    covs = [None, [[Fraction(0)] * d for _ in range(d)]]
    for size in range(2, n + 1):
        mean = [Fraction(0)] * d
        accum = [[Fraction(0)] * d for _ in range(d)]
        for i in range(1, size):
            j = size - i
            shift = toll(features, i, j)
            conditional_mean = [means[i][k] + means[j][k] + shift[k] for k in range(d)]
            for k in range(d):
                mean[k] += conditional_mean[k]
                for l in range(k + 1):
                    accum[k][l] += (covs[i][k][l] + covs[j][k][l]
                                    + conditional_mean[k] * conditional_mean[l])
        mean = [entry / (size - 1) for entry in mean]
        for k in range(d):
            for l in range(k + 1):
                accum[k][l] = accum[k][l] / (size - 1) - mean[k] * mean[l]
                accum[l][k] = accum[k][l]
        means.append(mean)
        covs.append(accum)
    return means[n], covs[n]


class Mahalanobis:
    """Symmetric rational elimination implementing the squared score on the image."""

    def __init__(self, mean, covariance):
        self.mean = tuple(mean)
        self.steps = []
        work = [row.copy() for row in covariance]
        d = len(mean)
        for i in range(d):
            variance = work[i][i]
            if variance == 0:
                continue
            factors = tuple(work[j][i] / variance for j in range(i + 1, d))
            self.steps.append((i, variance, factors))
            for j, factor in enumerate(factors, start=i + 1):
                for k in range(i + 1, d):
                    work[j][k] -= factor * work[i][k]

    @property
    def rank(self):
        return len(self.steps)

    def squared(self, profile):
        centered = [a - b for a, b in zip(profile, self.mean, strict=True)]
        value = Fraction(0)
        for i, variance, factors in self.steps:
            z = centered[i]
            value += z * z / variance
            for j, factor in enumerate(factors, start=i + 1):
                centered[j] -= factor * z
        return value


def exact_tail(observed, weights, score):
    """Return the strict upper tail and the atom mass as exact fractions."""
    strict, tied = 0, 0
    threshold = score.squared(observed)
    for shape, count in weights.items():
        value = score.squared(shape)
        strict += count * (value > threshold)
        tied += count * (value == threshold)
    total = sum(weights.values())
    return Fraction(strict, total), Fraction(tied, total)


def sample_profile(n, features, rng):
    """Sample a profile using independent uniform ordered root sizes."""
    sizes = [n]
    totals = [0] * len(features)
    while sizes:
        size = sizes.pop()
        if size <= 1:
            continue
        a = rng.randrange(1, size)
        b = size - a
        sizes.extend((a, b))
        for k, value in enumerate(toll(features, a, b)):
            totals[k] += value
    return tuple(totals)


def sampled_p(observed, score, n, features, samples, rng):
    """Conservative exchangeable rank calibration with ties included."""
    value = score.squared(observed)
    exceeds = sum(score.squared(sample_profile(n, features, rng)) >= value
                  for _ in range(samples))
    return Fraction(1 + exceeds, 1 + samples)
