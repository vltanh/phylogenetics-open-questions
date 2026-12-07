"""Exact partition function and pair marginals of a weighted matching model."""

from collections import defaultdict
from fractions import Fraction


def matching_marginals(length, weights):
    """Return (Z, marginal map) for nonnegative rational weights on edges (i, j)."""
    if length < 0:
        raise ValueError("length must be nonnegative")
    outgoing = [[] for _ in range(length)]
    for (left, right), weight in weights.items():
        if not 0 <= left < right < length or not isinstance(weight, (int, Fraction)) or weight < 0:
            raise ValueError("expected in-range edges with nonnegative rational weights")
        if weight:
            outgoing[left].append((right, weight))

    def transitions(index, mask):
        yield mask >> 1, 1, None
        if not mask & 1:
            for right, weight in outgoing[index]:
                bit = 1 << (right - index)
                if not mask & bit:
                    yield (mask | bit) >> 1, weight, right

    forward = [{0: 1}]
    for index in range(length):
        next_weights = defaultdict(int)
        for mask, prefix in forward[-1].items():
            for next_mask, weight, _ in transitions(index, mask):
                next_weights[next_mask] += prefix * weight
        forward.append(next_weights)

    partition = forward[-1][0]
    backward = {0: 1}
    edge_totals = defaultdict(int)
    for index in reversed(range(length)):
        previous = {}
        for mask, prefix in forward[index].items():
            suffix = 0
            for next_mask, weight, right in transitions(index, mask):
                contribution = weight * backward[next_mask]
                suffix += contribution
                if right is not None:
                    edge_totals[index, right] += prefix * contribution
            previous[mask] = suffix
        backward = previous
    return partition, {edge: Fraction(total, partition) for edge, total in edge_totals.items()}


def four_way(left, similarity, right, i, k):
    """Four-way Consistency at (i, k) for symmetric probability matrices."""
    return sum(
        left[i][j] * similarity[j][m] * right[k][m]
        for j in range(len(left))
        for m in range(len(right))
        if (j < i and m < k) or (j > i and m > k)
    )
