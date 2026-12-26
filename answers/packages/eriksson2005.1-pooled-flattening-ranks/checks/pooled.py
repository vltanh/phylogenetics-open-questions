"""Decode quartet refinements given a callable for compact subflattening rank."""

from math import isfinite
from operator import index


PAIRINGS = (
    ((0, 1), (2, 3)),
    ((0, 2), (1, 3)),
    ((0, 3), (1, 2)),
)


class Unresolved(ValueError):
    """A numerical rank, or a collection of counts, is inconsistent."""


def numerical_rank(singular_values, threshold):
    if not isfinite(threshold) or threshold <= 0:
        raise ValueError("the threshold must be finite and positive")
    rank = 0
    for value in singular_values:
        if not isfinite(value) or value < 0 or value == threshold:
            raise Unresolved("invalid singular value or equality at the threshold")
        rank += value > threshold
    return rank


def compact_features(pool, pairings, states):
    """Order nonconstant features by block, leaf, then indicated state."""
    sides = [[], []]
    for block, pairing in zip(pool, pairings, strict=True):
        for side, leaves in enumerate(PAIRINGS[pairing]):
            for leaf in leaves:
                sides[side].extend((4 * block + leaf, state) for state in range(states - 1))
    return sides


def compact_counts(sites, pool, pairings, states):
    """Build unnormalized subflattening from site vectors in block order."""
    left, right = compact_features(pool, pairings, states)
    counts = [[0] * (len(right) + 1) for _ in range(len(left) + 1)]
    for site in sites:
        left_nonzero = [0] + [i for i, (taxon, state) in enumerate(left, 1)
                              if site[taxon] == state]
        right_nonzero = [0] + [i for i, (taxon, state) in enumerate(right, 1)
                               if site[taxon] == state]
        for i in left_nonzero:
            for j in right_nonzero:
                counts[i][j] += 1
    return counts


def resolve_pools(pilot, states, rank_oracle, cap=None):
    """Return refined pairings and query count, or raise Unresolved.

    The oracle receives the block indices and tested pairing for each index.
    Its answer is the integer rank in the compact convention.
    """
    if not pilot or any(p not in range(len(PAIRINGS)) for p in pilot) or states < 2:
        raise ValueError("expected a nonempty pilot and at least two states")
    cap = len(pilot) if cap is None else cap
    if not 1 <= cap <= len(pilot):
        raise ValueError("the pool cap must be in [1, number of blocks]")
    corrected = list(pilot)
    calls = 0

    def wrong_count(pool, proposals):
        nonlocal calls
        calls += 1
        try:
            rank = index(rank_oracle(pool, proposals))
        except TypeError as error:
            raise Unresolved("expected an integer rank") from error
        score, remainder = divmod(rank - 1, states - 1)
        if remainder or not len(pool) <= score <= 2 * len(pool):
            raise Unresolved("rank outside the attainable lattice")
        return score - len(pool)

    def locate(pool, wrong):
        if wrong == 0:
            return []
        if wrong == len(pool):
            return list(pool)
        middle = len(pool) // 2
        first, second = pool[:middle], pool[middle:]
        first_count = wrong_count(first, tuple(pilot[i] for i in first))
        second_count = wrong - first_count
        if not 0 <= second_count <= len(second):
            raise Unresolved("inconsistent count after pool subtraction")
        return locate(first, first_count) + locate(second, second_count)

    wrong_blocks = []
    for i in range(0, len(pilot), cap):
        pool = tuple(range(i, min(i + cap, len(pilot))))
        wrong_blocks.extend(locate(pool, wrong_count(pool, tuple(pilot[j] for j in pool))))
    for block in wrong_blocks:
        first, second = [p for p in range(len(PAIRINGS)) if p != pilot[block]]
        tested_wrong = wrong_count((block,), (first,))
        corrected[block] = second if tested_wrong else first
    return tuple(corrected), calls
