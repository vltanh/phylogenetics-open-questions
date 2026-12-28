"""Recover a rooted comb of cherries from rooted binary gene trees.

Read a JSON array of gene trees on the same labels. A leaf is a string and an
internal node is a two-element array. Return a tree in the same representation
or null when the pairs or the order of distinct forks are ambiguous. The
paper specifies the branch ordering and backbone lengths for the guarantee.
"""
from collections import Counter
import json
import sys


def cherries(tree, leaves, counts):
    if isinstance(tree, str):
        if tree in leaves:
            raise ValueError(f"duplicate leaf {tree!r}")
        leaves.add(tree)
        return
    if not isinstance(tree, list) or len(tree) != 2:
        raise ValueError("expected a leaf label or two children")
    a, b = tree
    cherries(a, leaves, counts)
    cherries(b, leaves, counts)
    if isinstance(a, str) and isinstance(b, str):
        counts[tuple(sorted((a, b)))] += 1


def from_counts(labels, counts):
    labels = sorted(labels)
    if len(labels) < 5:
        raise ValueError("expected at least five taxa")
    top = {}
    for a in labels:
        candidates = [(counts[tuple(sorted((a, b)))], b) for b in labels if a != b]
        best = max(c for c, _ in candidates)
        winners = [b for c, b in candidates if c == best]
        if len(winners) == 1:
            top[a] = winners[0]
    pairs = [(a, b) for a, b in top.items() if a < b and top.get(b) == a]
    if len(pairs) != len(labels)//2:
        return None
    pairs.sort(key=counts.__getitem__)
    first = 1 if len(labels) % 2 else 2
    if any(counts[pairs[i-1]] == counts[pairs[i]] for i in range(first, len(pairs))):
        return None
    unpaired = set(labels) - {a for pair in pairs for a in pair}
    if unpaired:
        tree = unpaired.pop()
    else:
        tree = list(pairs.pop(0))
    for pair in pairs:
        tree = [tree, list(pair)]
    return tree


def recover(trees):
    counts = Counter()
    reference = None
    for tree in trees:
        labels = set()
        cherries(tree, labels, counts)
        if reference is None:
            reference = labels
        elif reference != labels:
            raise ValueError("all gene trees must have the same leaf set")
    if reference is None:
        raise ValueError("expected at least one gene tree")
    return from_counts(reference, counts)


if __name__ == "__main__":
    json.dump(recover(json.load(sys.stdin)), sys.stdout)
    print()
