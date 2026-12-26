"""Reference implementation for complete trees with continuous depth-band scales."""

from collections.abc import Sequence
from dataclasses import dataclass
from itertools import combinations
from math import exp, fsum, log, prod
from typing import TypeAlias

Tree: TypeAlias = int | tuple["Tree", ...]
Pattern: TypeAlias = tuple[int, ...]
Vector: TypeAlias = tuple[float, ...]


@dataclass(frozen=True)
class Result:
    rooted_hierarchy: Tree
    scales: tuple[float, ...]


def pair(a: int, b: int) -> tuple[int, int]:
    return (a, b) if a < b else (b, a)


def dot(a: Vector, b: Vector) -> float:
    return fsum(x * y for x, y in zip(a, b))


def root_likelihood(
    tree: Tree, depth: int, pattern: Pattern, q: int, fidelity: Sequence[float]
) -> Vector:
    """Normalize likelihood messages at every internal vertex."""
    if isinstance(tree, int):
        return tuple(float(i == pattern[tree]) for i in range(q))
    theta = fidelity[depth + 1]
    below = [root_likelihood(child, depth + 1, pattern, q, fidelity) for child in tree]
    shared = (1.0 - theta) / q
    values = tuple(prod(theta * child[i] + shared for child in below) for i in range(q))
    total = fsum(values)
    return tuple(value / total for value in values)


def call(tree: Tree, depth: int, pattern: Pattern, q: int, fidelity: Sequence[float]) -> Vector:
    likelihood = root_likelihood(tree, depth, pattern, q, fidelity)
    best = max(likelihood)
    count = likelihood.count(best)
    return tuple((1 / count if x == best else 0.0) for x in likelihood)


def leaf_means(sites: Sequence[Pattern], n: int) -> dict[tuple[int, int], float]:
    return {(i, j): sum(y[i] == y[j] for y in sites) / len(sites)
            for i, j in combinations(range(n), 2)}


def call_means(
    forest: Sequence[Tree], depth: int, sites: Sequence[Pattern],
    q: int, fidelity: Sequence[float],
) -> dict[tuple[int, int], float]:
    called = [tuple(call(tree, depth, y, q, fidelity) for y in sites) for tree in forest]
    return {(i, j): fsum(dot(x, y) for x, y in zip(called[i], called[j])) / len(sites)
            for i, j in combinations(range(len(forest)), 2)}


def ranked_blocks(
    means: dict[tuple[int, int], float], n: int, size: int
) -> list[tuple[int, ...]]:
    if n == size:
        return [tuple(range(n))]
    neighbors = []
    for i in range(n):
        candidates = sorted((j for j in range(n) if j != i),
                            key=lambda j: (-means[pair(i, j)], j))
        neighbors.append(tuple(sorted((i, *candidates[:size - 1]))))

    remaining = set(range(n))
    blocks = []
    while remaining:
        block = neighbors[min(remaining)]
        if any(j not in remaining or neighbors[j] != block for j in block):
            raise ValueError("Pair rankings do not yield a complete partition.")
        remaining.difference_update(block)
        blocks.append(block)
    return blocks


def centered(value: float, q: int) -> float:
    return (q * value - 1) / (q - 1)


def invert_fidelity(value: float, coefficient: float, bounds: tuple[float, float]) -> float:
    low, high = bounds
    clipped = min(exp(-2 * coefficient * low), max(exp(-2 * coefficient * high), value))
    return -log(clipped) / (2 * coefficient)


def scale_from_ratio(
    means: dict[tuple[int, int], float], siblings: list[tuple[int, ...]],
    grandparent_blocks: list[tuple[int, ...]], q: int, c: float, bounds: tuple[float, float],
) -> float:
    same_parent = {i: block[0] for block in siblings for i in block}
    sibling_total = cousin_total = 0.0
    for block in grandparent_blocks:
        u = block[0]
        v = next(x for x in block[1:] if same_parent[x] == same_parent[u])
        w = next(x for x in block[1:] if same_parent[x] != same_parent[u])
        sibling_total += means[pair(u, v)]
        cousin_total += means[pair(u, w)]
    s = centered(sibling_total / len(grandparent_blocks), q)
    if s <= 0:
        raise ValueError("The estimated centered sibling mean is nonpositive.")
    cousin = centered(cousin_total / len(grandparent_blocks), q)
    return invert_fidelity(cousin / s, c, bounds)


def reconstruct(
    batches: Sequence[Sequence[Pattern]], q: int, branching: int,
    depth_coefficients: Sequence[float], band_ends: Sequence[int], bounds: tuple[float, float],
) -> Result:
    """Use the pilot and one fresh batch per band, starting at the deepest band.

    The depth coefficients are listed from the root downward. The band ends
    are strictly increasing depth indices, ending at the leaf depth.
    """
    h = len(depth_coefficients)
    n = branching**h
    if (q < 2 or branching < 2 or not band_ends or band_ends[-1] != h
            or any(b <= a for a, b in zip((0, *band_ends), band_ends))
            or any(c <= 0 for c in depth_coefficients) or not 0 < bounds[0] <= bounds[1]
            or len(batches) != 1 + len(band_ends) or any(not sites for sites in batches)
            or any(len(y) != n or any(x < 0 or x >= q for x in y)
                   for sites in batches for y in sites)):
        raise ValueError("Invalid complete depth-band model or observed-site batches.")

    pilot = leaf_means(batches[0], n)
    bottom = ranked_blocks(pilot, n, branching)
    bottom_mean = fsum(pilot[group[0], group[1]] for group in bottom) / len(bottom)
    scales = [0.0] * len(band_ends)
    scales[-1] = invert_fidelity(centered(bottom_mean, q), depth_coefficients[-1], bounds)

    forest: list[Tree] = list(range(n))
    fidelity = [0.0] * (h + 1)
    for phase, j in enumerate(reversed(range(len(band_ends))), start=1):
        high = band_ends[j]
        low = 1 if j == 0 else band_ends[j - 1] + 1
        for depth in range(low, high + 1):
            fidelity[depth] = exp(-depth_coefficients[depth - 1] * scales[j])

        sites = batches[phase]
        for depth in range(high, low - 1, -1):
            if depth == 1:
                forest = [tuple(forest)]
                break
            means = leaf_means(sites, n) if depth == h else call_means(forest, depth, sites, q, fidelity)
            siblings = ranked_blocks(means, len(forest), branching)
            if depth == low:
                joint = ranked_blocks(means, len(forest), branching**2)
                scales[j - 1] = scale_from_ratio(
                    means, siblings, joint, q, depth_coefficients[depth - 2], bounds
                )
            forest = [tuple(forest[i] for i in block) for block in siblings]
    return Result(forest[0], tuple(scales))
