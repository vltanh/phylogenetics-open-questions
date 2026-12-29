"""Rational pruning enclosures for reversible flux-normalized generators."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def generator(rate, frequencies, fluxes):
    states = len(frequencies)
    pairs = list(combinations(range(states), 2))
    if (states < 2 or len(fluxes) != len(pairs) or any(p <= 0 for p in frequencies)
            or sum(frequencies) != 1 or any(p < 0 for p in fluxes)
            or sum(fluxes) != 1 or rate < 0):
        raise ValueError("need positive frequencies, normalized symmetric flux and nonnegative rate")
    q = [[F(0) for _ in range(states)] for _ in range(states)]
    for (i, j), weight in zip(pairs, fluxes, strict=True):
        half_flux = rate * weight / 2
        q[i][j] = half_flux / frequencies[i]
        q[j][i] = half_flux / frequencies[j]
    for i, row in enumerate(q):
        row[i] = -sum(row)
    return q


def transition(q, length, terms):
    states = len(q)
    if length < 0 or terms < 0:
        raise ValueError("nonnegative branch time and term budget required")
    Pk = [[F(int(i == j)) for j in range(states)] for i in range(states)]
    scale = max(-q[i][i] for i in range(states))
    x = scale * length
    if x == 0:
        return Pk, Pk
    terms = max(terms, int(x))
    P = [[Pk[i][j] + q[i][j] / scale for j in range(states)] for i in range(states)]
    enclosure_sum = [row.copy() for row in Pk]
    weight = normalizer = F(1)
    for k in range(1, terms + 1):
        Pk = [[sum(a * b for a, b in zip(row, col, strict=True))
               for col in zip(*P, strict=True)] for row in Pk]
        weight *= x / k
        normalizer += weight
        for i in range(states):
            for j in range(states):
                enclosure_sum[i][j] += weight * Pk[i][j]
    tail = weight * x / (terms + 1) / (1 - x / (terms + 2))
    lower = [[entry / (normalizer + tail) for entry in row] for row in enclosure_sum]
    upper = [[min(F(1), (entry + tail) / normalizer) for entry in row]
             for row in enclosure_sum]
    return lower, upper


def parse_tree(raw):
    if type(raw) is int and raw >= 0:
        return raw
    if not isinstance(raw, list) or not raw:
        raise ValueError("each internal node needs at least one descendant edge")
    edges = tuple((F(edge["length"]), parse_tree(edge["child"])) for edge in raw)
    if any(length < 0 for length, _ in edges):
        raise ValueError("negative branch length")
    return edges


def leaves(tree):
    if isinstance(tree, int):
        yield tree
    else:
        for _, child in tree:
            yield from leaves(child)


def total_length(tree):
    if isinstance(tree, int):
        return F(0)
    return sum(length + total_length(child) for length, child in tree)


def pattern_bounds(atom, observations, terms):
    rate, frequencies, fluxes = atom
    q = generator(rate, frequencies, fluxes)
    states = len(frequencies)
    kernels = {}

    def prune(tree, pattern):
        if isinstance(tree, int):
            state = pattern[tree]
            result = [F(int(state is None or i == state)) for i in range(states)]
            return result, result
        messages = []
        for length, child in tree:
            if length not in kernels:
                kernels[length] = transition(q, length, terms)
            low, high = kernels[length]
            below, above = prune(child, pattern)
            messages.append(([
                sum(x * y for x, y in zip(low[i], below, strict=True))
                for i in range(states)
            ], [
                min(F(1), sum(x * y for x, y in zip(high[i], above, strict=True)))
                for i in range(states)
            ]))
        return ([prod(low[i] for low, _ in messages) for i in range(states)],
                [prod(high[i] for _, high in messages) for i in range(states)])

    columns = []
    for tree, pattern, _ in observations:
        low, high = prune(tree, pattern)
        columns.append((sum(f * x for f, x in zip(frequencies, low, strict=True)),
                        sum(f * x for f, x in zip(frequencies, high, strict=True))))
    return columns


def simplex_grid(size, divisor):
    if size == 1:
        yield (F(1),)
        return

    def integer_compositions(left, count):
        if count == 1:
            yield (left,)
            return
        for part in range(left + 1):
            for suffix in integer_compositions(left - part, count - 1):
                yield (part,) + suffix

    for composition in integer_compositions(divisor, size):
        yield tuple(F(part, divisor) for part in composition)


def matrix_grid(states, floor, minimum_rate, maximum_rate, divisor):
    rates = sorted({minimum_rate + (maximum_rate - minimum_rate) * F(j, divisor)
                    for j in range(divisor + 1)} | {F(1)})
    frequencies = [tuple(floor + (1 - states * floor) * x for x in coordinates)
                   for coordinates in simplex_grid(states, divisor)]
    fluxes = list(simplex_grid(states * (states - 1) // 2, divisor))
    yield from product(rates, frequencies, fluxes)


def cover_error(total_time, states, floor, maximum_rate, minimum_rate, divisor):
    """Root/edge total variation bound between a matrix and a covering point."""
    width_r = (maximum_rate - minimum_rate) / divisor
    width_pi = (1 - states * floor) / divisor
    width_flux_l1 = F(states * (states - 1) // 2, divisor)
    q_bound = ((width_r + maximum_rate * width_flux_l1) / floor
               + maximum_rate * width_pi / (floor * floor))
    return min(F(1), (states * width_pi + total_time * q_bound) / 2)
