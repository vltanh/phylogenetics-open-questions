"""Exact dyadic confidence graph for aligned DNA under the JC69 model."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import comb


@dataclass(frozen=True)
class Threshold:
    lower_width_fidelity: Fraction
    upper_width_fidelity: Fraction
    edges: frozenset[tuple[int, int]]
    saturated_pairs: int


def tail_numerator(sites, size, cut, grid, upper_tail):
    if size == 0 or size == grid:
        certain = 0 if size == 0 else sites
        succeeds = certain >= cut if upper_tail else certain <= cut
        return grid ** sites if succeeds else 0
    start, stop = (cut, sites) if upper_tail else (0, cut)
    term = comb(sites, start) * size ** start * (grid - size) ** (sites - start)
    total = term
    for i in range(start, stop):
        term = term * (sites - i) * size // ((i + 1) * (grid - size))
        total += term
    return total


def outer_interval(sites, count, tail_error, bits):
    """Outward-rounded equal-tailed Clopper–Pearson mismatch interval."""
    grid = 1 << bits
    common = grid ** sites * tail_error.numerator
    scale = tail_error.denominator
    if count == 0:
        lower = 0
    else:
        lo, hi = 0, grid
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if scale * tail_numerator(sites, mid, count, grid, True) <= common:
                lo = mid
            else:
                hi = mid
        lower = lo
    if count == sites:
        upper = grid
    else:
        lo, hi = 0, grid
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if scale * tail_numerator(sites, mid, count, grid, False) <= common:
                hi = mid
            else:
                lo = mid
        upper = hi
    return Fraction(lower, grid), Fraction(upper, grid)


def spanning_bottleneck(matrix):
    """Highest threshold for which similarity edges at or above it connect."""
    n = len(matrix)
    remaining = list(range(1, n))
    best = list(matrix[0])
    threshold = best[0]
    while remaining:
        taxon = max(remaining, key=best.__getitem__)
        remaining.remove(taxon)
        threshold = min(threshold, best[taxon])
        for other in remaining:
            best[other] = max(best[other], matrix[taxon][other])
    return threshold


def confidence_threshold(sequences, alpha=Fraction(1, 20), bits=16):
    """Return conservative d-width bounds as JC69 fidelities and graph edges.

    Distance D is represented by exp(-4D/3), including zero for infinity.
    Consequently the lower width bound has the larger fidelity endpoint.
    """
    number = len(sequences)
    if number < 4 or not 0 < alpha < 1 or bits < 1:
        raise ValueError("Require at least four taxa, 0 < alpha < 1, and positive precision.")
    sites = len(sequences[0])
    if not sites or any(len(s) != sites or set(s) - set("ACGT") for s in sequences):
        raise ValueError("Require equal-length nonempty sequences over A, C, G, and T.")
    tail_error = Fraction(alpha) / (number * (number - 1))
    lower = [[Fraction(1)] * number for _ in range(number)]
    upper = [[Fraction(1)] * number for _ in range(number)]
    intervals = {}
    pairs = list(combinations(range(number), 2))
    for i, j in pairs:
        count = sum(a != b for a, b in zip(sequences[i], sequences[j], strict=True))
        if count not in intervals:
            intervals[count] = outer_interval(sites, count, tail_error, bits)
        p_lower, p_upper = intervals[count]
        lower[i][j] = lower[j][i] = max(Fraction(0), 1 - Fraction(4, 3) * p_upper)
        upper[i][j] = upper[j][i] = max(Fraction(0), 1 - Fraction(4, 3) * p_lower)
    q = spanning_bottleneck(lower) ** 3
    edges = frozenset((i, j) for i, j in pairs if upper[i][j] >= q)
    return Threshold(spanning_bottleneck(upper), q, edges,
                     sum(lower[i][j] == 0 for i, j in pairs))
