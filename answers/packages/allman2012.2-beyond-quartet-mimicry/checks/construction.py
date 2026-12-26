"""Exact centered moments and positive-grid mixtures of two-state tree laws."""

from fractions import Fraction as Q
from itertools import combinations
from math import prod


def subsets(mask):
    """Yield all submasks, including the full mask and zero."""
    selected = mask
    while True:
        yield selected
        if selected == 0:
            break
        selected = (selected - 1) & mask


def monomial(values, mask):
    return prod(v for i, v in enumerate(values) if mask & (1 << i))


def centered_stationary(p, degree):
    return (1 - p) * (-p) ** degree + p * (1 - p) ** degree


def check_splits(n, internal):
    """Require a compatible list of nontrivial edge splits for a resolved tree."""
    full = (1 << n) - 1
    masks = [s for s, _ in internal]
    if (len(masks) != n - 3 or any(s < 0 or s > full for s in masks)
            or any(not 2 <= s.bit_count() <= n - 2 for s in masks)
            or len({min(s, full ^ s) for s in masks}) != len(masks)):
        raise ValueError("expected the internal splits of a resolved tree")
    for a, b in combinations(masks, 2):
        if a & b and a & (full ^ b) and b & (full ^ a) and full & ~(a | b):
            raise ValueError("incompatible splits")
    if any(not 0 < f < 1 for _, f in internal):
        raise ValueError("internal fidelities must be strictly between zero and one")


def internal_factors(n, p, internal):
    """Random-refresh expansion with unit pendant fidelities."""
    result = [Q(0)] * (1 << n)
    stationary = [centered_stationary(p, j) for j in range(n + 1)]
    for refreshed in range(1 << len(internal)):
        weight = Q(1)
        blocks = [(1 << n) - 1]
        for j, (split, f) in enumerate(internal):
            if refreshed & (1 << j):
                weight *= 1 - f
                blocks = [piece for block in blocks for piece in (block & split, block & ~split)
                          if piece]
            else:
                weight *= f
        for mask in range(1 << n):
            result[mask] += weight * prod(stationary[(mask & block).bit_count()]
                                          for block in blocks)
    return tuple(result)


def law_moments(p, pendant, internal):
    factors = internal_factors(len(pendant), p, internal)
    return tuple(f * monomial(pendant, mask) for mask, f in enumerate(factors))


def grid_weights(lo, hi, moments):
    """Apply the inverse of the tensor-product evaluation matrix."""
    n = len(lo)
    numbers = []
    for vertex in range(1 << n):
        slopes = []
        constants = []
        for i, (low, high) in enumerate(zip(lo, hi, strict=True)):
            scale = 1 / (high - low)
            if vertex & (1 << i):
                slopes.append(scale)
                constants.append(-low * scale)
            else:
                slopes.append(-scale)
                constants.append(high * scale)
        outside = (1 << n) - 1
        weight = sum(moment * monomial(slopes, mask) * monomial(constants, outside ^ mask)
                     for mask, moment in enumerate(moments))
        numbers.append(weight)
    return tuple(numbers)


def grid_mixture(p, source, target, target_pendant, center, lo, hi):
    """Find a positive grid representation when the target is near the common star."""
    n = len(center)
    check_splits(n, source)
    check_splits(n, target)
    if not 0 < p < 1 or not (len(lo) == len(hi) == len(target_pendant) == n):
        raise ValueError("invalid stationary probability or dimensions")
    if any(not 0 < a < s < b < 1 for a, s, b in zip(lo, center, hi)):
        raise ValueError("expected strictly positive interior grid around the center")
    if any(not 0 < x < 1 for x in target_pendant):
        raise ValueError("target pendant fidelities must lie in (0,1)")

    source_factors = internal_factors(n, p, source)
    desired = law_moments(p, target_pendant, target)
    symmetric = p == Q(1, 2)
    count = n - 1 if symmetric else n
    grid_moments = []
    for b in range(1 << count):
        if symmetric:
            a = b | ((b.bit_count() % 2) << (n - 1))
            scale = center[-1] if a != b else Q(1)
        elif b.bit_count() == 1:
            grid_moments.append(monomial(center, b))
            continue
        else:
            a, scale = b, Q(1)
        if not source_factors[a]:
            raise ValueError("an observable source factor vanished")
        grid_moments.append(desired[a] / (scale * source_factors[a]))

    weights = grid_weights(lo[:count], hi[:count], grid_moments)
    if any(w <= 0 for w in weights):
        raise ValueError("target moment vector lies outside the positive grid certificate")
    configs = [
        tuple(hi[i] if vertex & (1 << i) else lo[i] for i in range(count)) +
        (tuple(center[-1:]) if symmetric else ())
        for vertex in range(1 << count)
    ]
    return tuple(zip(weights, configs, strict=True))


def null_direction(columns):
    """Find a nonzero rational null vector by row reduction."""
    matrix = [list(row) for row in zip(*columns, strict=True)]
    width = len(columns)
    pivots = []
    for col in range(width):
        pivot = next((r for r in range(len(pivots), len(matrix)) if matrix[r][col]), None)
        if pivot is None:
            continue
        position = len(pivots)
        matrix[pivot], matrix[position] = matrix[position], matrix[pivot]
        factor = matrix[position][col]
        matrix[position] = [v / factor for v in matrix[position]]
        for row, values in enumerate(matrix):
            if row != position and values[col]:
                multiplier = values[col]
                matrix[row] = [v - multiplier * u for v, u in zip(values, matrix[position])]
        pivots.append(col)
    free = next(i for i in range(width) if i not in pivots)
    direction = [Q(0)] * width
    direction[free] = Q(1)
    for i, col in enumerate(pivots):
        direction[col] = -matrix[i][free]
    return direction


def compress(mixture, p, internal):
    """Carathéodory reduction by rational null vectors, keeping grid vertices."""
    weights, configs = map(list, zip(*mixture, strict=True))
    n = len(configs[0])
    bound = (1 << (n - 1)) if p == Q(1, 2) else (1 << n) - n
    columns = [law_moments(p, x, internal) for x in configs]
    while len(weights) > bound:
        direction = null_direction(columns)
        step = min(w / d for w, d in zip(weights, direction) if d > 0)
        new_weights = [w - step * d for w, d in zip(weights, direction)]
        kept = [i for i, w in enumerate(new_weights) if w > 0]
        weights = [new_weights[i] for i in kept]
        configs = [configs[i] for i in kept]
        columns = [columns[i] for i in kept]
    return tuple(zip(weights, configs, strict=True))


def pattern_mass(p, moments, pattern):
    """Invert all centered subset moments by expanding leaf indicators."""
    n = len(moments).bit_length() - 1
    full = (1 << n) - 1
    return sum(moment * (-1) ** (mask & ~pattern).bit_count()
               * p ** (pattern & ~mask).bit_count()
               * (1 - p) ** (full & ~(mask | pattern)).bit_count()
               for mask, moment in enumerate(moments))
