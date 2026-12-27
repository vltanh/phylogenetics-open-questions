"""Fourier inverse and per-position certificates for abstract binary traces."""

from cmath import exp
from dataclasses import dataclass
from fractions import Fraction
from itertools import islice
from math import fsum, isfinite, pi


@dataclass(frozen=True)
class Reconstruction:
    estimates: tuple[float, ...]
    error_bounds: tuple[float, ...]
    certified: tuple[int | None, ...]


def empirical_means(traces, refresh, cutoff):
    """Treat padded sites as zero after centering, and return both directions."""
    if not 0 <= refresh <= 1 or cutoff < 1:
        raise ValueError("expected a refresh probability and positive cutoff")
    forward = [0.0] * cutoff
    reverse = [0.0] * cutoff
    count = 0
    for trace in traces:
        for i, bit in enumerate(islice(trace, cutoff)):
            forward[i] += bit - refresh
        for i, bit in enumerate(islice(reversed(trace), cutoff)):
            reverse[i] += bit - refresh
        count += 1
    if count == 0:
        raise ValueError("at least one trace is required")
    return tuple(v / count for v in forward), tuple(v / count for v in reverse)


def points(root_length, c):
    """Power-of-two circle nodes for a polynomial of degree root_length - 1."""
    if root_length < 1 or c < 0:
        raise ValueError("expected a positive root length and nonnegative family parameter")
    size = 1 << (root_length - 1).bit_length()
    nodes = [exp(2j * pi * index / size) for index in range(size)]
    return tuple((c + (1 + c) * w) / (1 + c + c * w) for w in nodes)


def evaluate(coefficients, z):
    total = 0j
    for coefficient in reversed(coefficients):
        total = total * z + coefficient
    return total


def negative_dft(values):
    """Unnormalized negative-sign transform by radix-two recursion."""
    if len(values) == 1:
        return list(values)
    half = len(values) // 2
    even = negative_dft(values[::2])
    odd = negative_dft(values[1::2])
    rotated = [exp(-2j * pi * i / len(values)) * odd[i] for i in range(half)]
    return ([a + b for a, b in zip(even, rotated)]
            + [a - b for a, b in zip(even, rotated)])


def invert_samples(samples, root_length, radius, refresh, input_error, coefficient_error):
    """Errors are supplied bounds, not estimates from internal floating-point arithmetic."""
    if not 0 < radius <= 1 or not 0 <= refresh <= 1 or root_length < 1:
        raise ValueError("invalid radius, refresh or root length")
    if not isfinite(input_error) or input_error < 0:
        raise ValueError("supply a finite nonnegative Fourier input error bound")
    if not isfinite(coefficient_error) or coefficient_error < 0:
        raise ValueError("supply a finite nonnegative coefficient calculation error bound")
    size = len(samples)
    if size < root_length or size & (size - 1):
        raise ValueError("need a power-of-two number of Fourier values, at least the root length")
    b = [value.real / size for value in negative_dft(samples)[:root_length]]
    a = 1 - radius
    estimates, bounds, labels = [], [], []
    for i in range(root_length):
        try:
            weight = radius**(-i)
            terms, weights = [], []
            for j in range(i, root_length):
                terms.append(b[j] * weight)
                weights.append(abs(weight))
                weight *= -a * (j + 1) / (radius * (j - i + 1))
            value = fsum(terms) + refresh
            error = fsum(weights) * input_error + coefficient_error
        except (OverflowError, ValueError):
            value, error = float("nan"), float("inf")
        estimates.append(value)
        bounds.append(error)
        labels.append(int(value > 0.5) if isfinite(value) and error < 0.5 else None)
    return Reconstruction(tuple(estimates), tuple(bounds), tuple(labels))


def invert_means(means, root_length, beta, c, attenuation, refresh,
                 input_error, coefficient_error, reverse=False):
    """Invert the empirical positional means in either direction.

    input_error bounds errors in the normalized Fourier values, including
    truncation, sampling, parameter and raw evaluation errors if present.
    coefficient_error covers all arithmetic after those values are obtained.
    """
    if attenuation <= 0:
        raise ValueError("attenuation must be positive")
    z_grid = points(root_length, c)
    values = [evaluate(means, z) / attenuation for z in z_grid]
    if reverse:
        values = [value * (1 + c * (1 - z)) for value, z in zip(values, z_grid)]
    result = invert_samples(values, root_length, beta / (1 + 2 * c), refresh,
                            input_error, coefficient_error)
    if reverse:
        return Reconstruction(result.estimates[::-1], result.error_bounds[::-1],
                              result.certified[::-1])
    return result


def choose_direction(forward, reverse):
    """Use the better certified bound for each position."""
    if len(forward.estimates) != len(reverse.estimates):
        raise ValueError("the two reconstructions must have the same length")
    choices = [forward if left <= right else reverse
               for left, right in zip(forward.error_bounds, reverse.error_bounds)]
    return Reconstruction(tuple(result.estimates[i] for i, result in enumerate(choices)),
                          tuple(result.error_bounds[i] for i, result in enumerate(choices)),
                          tuple(result.certified[i] for i, result in enumerate(choices)))


def forward_mean_map(root_length, positions, beta, c, attenuation):
    """Construct the truncated forward mean matrix with exact rational arithmetic."""
    beta, c, attenuation = map(Fraction, (beta, c, attenuation))
    if positions < 1 or root_length < 1 or c < 0 or not 0 < beta <= 1 + c or attenuation <= 0:
        raise ValueError("expected a valid family model and positive matrix dimensions")
    d0, d1 = 1 + c, -c
    n0, n1 = d0 - beta, d1 + beta
    first = [attenuation] + [Fraction(0)] * (positions - 1)
    columns = [first]
    for _ in range(1, root_length):
        prior = columns[-1]
        column = [n0 * prior[0] / d0]
        for j in range(1, positions):
            column.append((n0 * prior[j] + n1 * prior[j-1] - d1 * column[-1]) / d0)
        columns.append(column)
    return tuple(zip(*columns))


def prefix_decode(matrix, empirical, refresh, tolerance, feasible):
    """Decode using a supplied certified linear feasibility routine.

    The callback accepts (matrix, lower, upper, bounds) and decides whether
    lower <= matrix @ candidate <= upper with the given per-coordinate bounds.
    The tolerance covers the empirical and matrix approximation errors jointly.
    """
    empirical = tuple(map(Fraction, empirical))
    p, tolerance = Fraction(refresh), Fraction(tolerance)
    if not matrix or len(matrix) != len(empirical) or tolerance < 0 or not 0 <= p <= 1:
        raise ValueError("expected a nonempty mean system and a valid tolerance and refresh law")
    m = len(matrix[0])
    if m == 0 or any(len(row) != m for row in matrix):
        raise ValueError("expected a rectangular mean matrix for a nonempty root")
    centered = [v + p * sum(row) for v, row in zip(empirical, matrix)]
    lower = tuple(v - tolerance for v in centered)
    upper = tuple(v + tolerance for v in centered)
    prefix = []
    for i in range(m):
        before = [(b, b) for b in prefix]
        after = [(0, 1)] * (m - i - 1)
        flags = [feasible(matrix, lower, upper, before + [(b, b)] + after) for b in (0, 1)]
        if flags[0] == flags[1]:
            return tuple(prefix) + (None,) * (m - i)
        prefix.append(int(flags[1]))
    return tuple(prefix)
