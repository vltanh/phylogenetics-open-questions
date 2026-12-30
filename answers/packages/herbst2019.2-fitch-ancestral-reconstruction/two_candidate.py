"""Root estimation on a known binary topology without branch lengths.

Use integer labels from 0 through alphabet_size - 1 for tips, and a pair of
subtrees for each fork. Supply random.Random(seed) for a reproducible estimate.
"""
from itertools import combinations, product
from random import Random


def merge_outcomes(alphabet_size, left, right):
    """Equiprobable outgoing messages for a pair of one- or two-state sets."""
    common = left & right
    if common:
        return (common,)
    if alphabet_size == 3 and len(left | right) == 3:
        return tuple(frozenset(pair) for pair in combinations(sorted(left | right), 2))
    return tuple(frozenset(pair) for pair in product(sorted(left), sorted(right)))


def reconstruct(tree, alphabet_size, rng=None):
    """Return one root label; each fork sends at most two candidate labels."""
    if alphabet_size < 2:
        raise ValueError("At least two states are required")
    rng = Random() if rng is None else rng
    merge = object()
    stack = [tree]
    messages = []
    while stack:
        node = stack.pop()
        if node is merge:
            right, left = messages.pop(), messages.pop()
            messages.append(rng.choice(merge_outcomes(alphabet_size, left, right)))
        elif isinstance(node, int):
            if not 0 <= node < alphabet_size:
                raise ValueError("A tip label is outside the specified alphabet")
            messages.append(frozenset((node,)))
        else:
            left, right = node
            stack.extend((merge, right, left))
    return rng.choice(sorted(messages[0]))
