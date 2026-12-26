"""Exhaustively compare the witness test with edge splits on small trees."""

from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from supported import distance_table, displayed_pairing, split_key, weighted_quartets


def binary_trees(last):
    if last == 3:
        yield ((0, -1), (1, -1), (2, -1))
        return
    vertex, leaf = -(last - 2), last - 1
    for tree in binary_trees(last - 1):
        for edge, (a, b) in enumerate(tree):
            yield tree[:edge] + tree[edge + 1:] + ((a, vertex), (b, vertex), (leaf, vertex))


def without_edges(tree, contractions):
    representative = {}
    def find(node):
        while node in representative:
            node = representative[node]
        return node

    for a, b in contractions:
        representative[find(a)] = find(b)

    return tuple((find(a), find(b)) for a, b in tree if find(a) != find(b))


def witnesses(tree, quartet):
    resolved = set()
    for excluded, (left, _) in enumerate(tree):
        reached = {left}
        pending = [left]
        while pending:
            node = pending.pop()
            for edge, (a, b) in enumerate(tree):
                if edge == excluded or (node != a and node != b):
                    continue
                other = b if a == node else a
                if other not in reached:
                    reached.add(other)
                    pending.append(other)
        inside = [copy for copy in quartet if copy in reached]
        outside = [copy for copy in quartet if copy not in reached]
        if len(inside) == 2:
            resolved.add(split_key(*inside, *outside))
    assert len(resolved) <= 1
    return resolved


checked = 0
for count in range(4, 7):
    copies = set(range(count))
    for binary in binary_trees(count):
        internal = [(a, b) for a, b in binary if max(a, b) < 0]
        for size in range(len(internal) + 1):
            for contraction in combinations(internal, size):
                tree = without_edges(binary, contraction)
                distances = distance_table(tree, copies)
                for quartet in combinations(sorted(copies), 4):
                    pairing = displayed_pairing(distances, quartet)
                    fast = {split_key(*pairing)} if pairing else set()
                    assert fast == witnesses(tree, quartet)
                    checked += 1

with_two_copies = dict(
    root="r",
    children={"r": ["u", "v"], "u": ["b", "c"], "v": ["at", "d"], "at": ["a1", "a2"]},
    species={"a1": "A", "a2": "A", "b": "B", "c": "C", "d": "D"},
    speciations={"r"},
)
contracted = [("x", "at"), ("x", "b"), ("x", "c"), ("x", "d"), ("at", "a1"), ("at", "a2")]
binary = [("u", "v"), ("u", "b"), ("u", "c"), ("v", "d"), ("v", "at"), ("at", "a1"), ("at", "a2")]
assert weighted_quartets(contracted, **with_two_copies) == {}
assert weighted_quartets(binary, **with_two_copies) == {split_key("A", "D", "B", "C"): 1}
print(f"{checked} four-point/edge comparisons and the multicopy masking check passed")
