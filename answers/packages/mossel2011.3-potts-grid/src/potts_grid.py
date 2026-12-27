"""Reference reconstruction over exact rational fidelities and pattern counts."""

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from typing import TypeAlias


@dataclass(frozen=True)
class Clade:
    children: tuple[tuple["Tree", int], ...]


Tree: TypeAlias = int | Clade
Pattern: TypeAlias = tuple[int, ...]


@dataclass(frozen=True)
class SuppressedRoot:
    left: Tree
    right: Tree
    length: int


def root_likelihood(
    tree: Tree, pattern: Pattern, q: int, step: Fraction
) -> tuple[Fraction, ...]:
    """Return the leaf-pattern likelihood conditional on each root state."""
    if isinstance(tree, int):
        return tuple(Fraction(x == pattern[tree]) for x in range(q))

    law = [Fraction(1)] * q
    for child, units in tree.children:
        below = root_likelihood(child, pattern, q, step)
        fidelity = step**units
        shared = (1 - fidelity) * sum(below) / q
        law = [value * (fidelity * term + shared) for value, term in zip(law, below)]
    return tuple(law)


def call(
    tree: Tree, pattern: Pattern, q: int, step: Fraction
) -> tuple[tuple[Fraction, ...], Fraction]:
    """Uniform ML tie distribution and the maximum posterior probability."""
    likelihood = root_likelihood(tree, pattern, q, step)
    best = max(likelihood)
    ties = likelihood.count(best)
    return tuple(Fraction(x == best, ties) for x in likelihood), best / sum(likelihood)


def agreement(left: Sequence[Fraction], right: Sequence[Fraction]) -> Fraction:
    return sum((a * b for a, b in zip(left, right)), Fraction())


def retained_distances(
    forest: Sequence[Tree], patterns: Mapping[Pattern, int | Fraction],
    q: int, step: Fraction, top: int,
) -> dict[tuple[int, int], int]:
    """Calibrate calls on the supplied clades and retain distances of at most 6g."""
    count = sum(patterns.values())
    pair_index = tuple(combinations(range(len(forest)), 2))
    call_totals = [Fraction()] * len(forest)
    pair_totals = dict.fromkeys(pair_index, Fraction())
    for pattern, weight in patterns.items():
        decoded = [call(tree, pattern, q, step) for tree in forest]
        for i, (_, maximum) in enumerate(decoded):
            call_totals[i] += weight * maximum
        for i, j in pair_index:
            pair_totals[i, j] += weight * agreement(decoded[i][0], decoded[j][0])

    estimates = [(q * total / count - 1) / (q - 1) for total in call_totals]
    if any(a <= 0 for a in estimates):
        raise ValueError("A reconstructed root has no positive estimated fidelity.")
    grid = tuple(step**units for units in range(6 * top + 2))
    threshold = (grid[-2] + grid[-1]) / 2
    distances = {}
    for i, j in pair_index:
        raw = (q * pair_totals[i, j] / count - 1) / (q - 1)
        adjusted = raw / (estimates[i] * estimates[j])
        if adjusted > threshold:
            distances[i, j] = min(range(len(grid) - 1), key=lambda m: abs(adjusted - grid[m]))
    return distances


def pair(a: int, b: int) -> tuple[int, int]:
    return (a, b) if a < b else (b, a)


def sibling_blocks(
    size: int, branching: int, top: int, distances: Mapping[tuple[int, int], int]
) -> list[tuple[int, ...]]:
    """Identify sibling blocks from the short distances on one complete frontier."""
    candidates = {ij for ij, length in distances.items() if 0 < length <= 2 * top}
    for a, b, c, d in combinations(range(size), 4):
        pairings = (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))
        if any(ij not in distances for pairing in pairings for ij in pairing):
            continue
        totals = [sum(distances[ij] for ij in pairing) for pairing in pairings]
        best = min(totals)
        if totals.count(best) == 1:
            for index, pairing in enumerate(pairings):
                if totals[index] > best:
                    candidates.difference_update(pairing)

    remaining = set(range(size))
    blocks = []
    while remaining:
        first = min(remaining)
        block = (first, *(j for j in sorted(remaining - {first}) if (first, j) in candidates))
        if len(block) != branching or any(ij not in candidates for ij in combinations(block, 2)):
            raise ValueError("The short quartet checks failed to produce sibling blocks.")
        remaining.difference_update(block)
        blocks.append(block)
    if len(candidates) != len(blocks) * branching * (branching - 1) // 2:
        raise ValueError("The short quartet checks gave conflicting sibling blocks.")
    return blocks


def parent_block(
    forest: Sequence[Tree], block: tuple[int, ...],
    distances: Mapping[tuple[int, int], int], top: int,
) -> Clade:
    """Recover the entering edge to each child using one retained triple."""
    children = []
    for u in block:
        v = next(v for v in block if v != u)
        witness = next(
            (w for w in range(len(forest))
             if w not in (u, v) and pair(u, w) in distances and pair(v, w) in distances),
            None,
        )
        if witness is None:
            raise ValueError("A sibling pair has no retained triple witness.")
        doubled = distances[pair(u, v)] + distances[pair(u, witness)] - distances[pair(v, witness)]
        length, remainder = divmod(doubled, 2)
        if remainder or not 1 <= length <= top:
            raise ValueError("The triple gives an invalid grid edge.")
        children.append((forest[u], length))
    return Clade(tuple(children))


def reconstruct(
    patterns: Mapping[Pattern, int | Fraction], q: int, branching: int,
    step: Fraction, top: int,
) -> Tree | SuppressedRoot:
    """Recover a complete b-ary tree, measuring lengths in integer grid units."""
    if not patterns or q < 2 or branching < 2 or not 0 < step < 1 or top < 1:
        raise ValueError("Invalid alphabet, grid, branching factor, or input patterns.")
    leaves = len(next(iter(patterns)))
    if not leaves or any(len(y) != leaves or weight <= 0 or any(not 0 <= x < q for x in y)
                        for y, weight in patterns.items()):
        raise ValueError("Pattern counts and alphabet must be valid.")
    remainder = leaves
    while remainder > 1 and remainder % branching == 0:
        remainder //= branching
    if remainder != 1:
        raise ValueError("The leaf count must be a power of the branching degree.")

    forest: Sequence[Tree] = list(range(leaves))
    while len(forest) > 1:
        distances = retained_distances(forest, patterns, q, step, top)
        if branching == len(forest) == 2:
            length = distances.get((0, 1), 0)
            if not 2 <= length <= 2 * top:
                raise ValueError("The two remaining clades lack a valid connecting edge.")
            return SuppressedRoot(forest[0], forest[1], length)
        blocks = sibling_blocks(len(forest), branching, top, distances)
        forest = [parent_block(forest, block, distances, top) for block in blocks]
    return forest[0]
