"""Compare the anchored exact algorithm with exhaustive labelled isomorphism."""

from collections import Counter, defaultdict
from itertools import permutations, product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "implementation"))
from distance import RootedDAG, distance, isomorphic


def dags(n):
    possible_parents = [
        [tuple((u, v) for u in range(v) if mask & (1 << u))
         for mask in range(1, 1 << v)]
        for v in range(1, n)
    ]
    for parents in product(*possible_parents):
        arcs = tuple(arc for incoming in parents for arc in incoming)
        leaves = set(range(n)) - {u for u, _ in arcs}
        labels = {v: k for k, v in enumerate(sorted(leaves))}
        yield RootedDAG.from_arcs(arcs, labels)


def find_labels(network, start, excluded=None):
    result = set()
    stack = [start] if start != excluded else []
    visited = set()
    while stack:
        v = stack.pop()
        if v in visited:
            continue
        visited.add(v)
        if v in network.labels:
            result.add(network.labels[v])
        stack.extend(w for w in network.children[v] if w != excluded)
    return frozenset(result)


def original_counts(network):
    return Counter(find_labels(network, v) for _, v in network.arcs)


def brute_iso(first, second):
    if len(first.order) != len(second.order):
        return False
    position = {label: v for v, label in second.labels.items()}
    prescribed = {v: position[label] for v, label in first.labels.items()}
    prescribed[first.root] = second.root
    left = [v for v in first.order if v not in prescribed]
    right = [v for v in second.order if v not in prescribed.values()]
    if len(left) != len(right):
        return False
    for order in permutations(right):
        mapping = prescribed | dict(zip(left, order))
        if {(mapping[u], mapping[v]) for u, v in first.arcs} == second.arcs:
            return True
    return False


def renamed(network):
    names = {v: f"renamed {i}" for i, v in enumerate(reversed(network.order))}
    return RootedDAG.from_arcs(
        ((names[u], names[v]) for u, v in network.arcs),
        {names[v]: label for v, label in network.labels.items()},
    )


def direct_examples():
    tree = RootedDAG.from_arcs([("r", "a"), ("r", "b")], {"a": 1, "b": 2})
    subdivision = RootedDAG.from_arcs(
        [("r", "u"), ("u", "v"), ("v", "a"), ("r", "b")], {"a": 1, "b": 2}
    )
    assert distance(tree, subdivision) == 1
    assert distance(tree, subdivision, use_multiplicities=True) == 2

    arcs = [("r", "p"), ("r", "q"), ("p", "a"), ("q", "b"),
            ("p", "h"), ("q", "h"), ("h", "c")]
    diamond = RootedDAG.from_arcs(arcs, {"a": 1, "b": 2, "c": 3})
    shortcut = RootedDAG.from_arcs([*arcs, ("r", "h")], diamond.labels)
    assert distance(diamond, shortcut) == 1
    assert isomorphic(diamond, renamed(diamond))

    invisible_arcs = [(v, w) for v in "ijl" for w in "hk"] + [
        ("h", "a"), ("k", "b"), ("r", "i"), ("r", "l")
    ]
    invisible1 = RootedDAG.from_arcs(invisible_arcs + [("r", "j")], {"a": 1, "b": 2})
    invisible2 = RootedDAG.from_arcs(invisible_arcs + [("i", "j")], invisible1.labels)
    assert original_counts(invisible1) == original_counts(invisible2)
    assert not isomorphic(invisible1, invisible2)
    assert isomorphic(invisible1, renamed(invisible1))
    return True


def main():
    networks = [network for n in range(1, 6) for network in dags(n)]
    by_labels = defaultdict(list)
    original = {}
    for network in networks:
        by_labels[len(network.labels)].append(network)
        reachable = set(network.labels.values())
        strict = network.strict_clusters()
        assert all(strict[v] == reachable - find_labels(network, network.root, v)
                   for v in network.order)
        original[id(network)] = original_counts(network)
        assert isomorphic(network, renamed(network))
    checked = 0
    triangles = 0
    for group in by_labels.values():
        minimal = {}
        refined = {}
        for ai, first in enumerate(group):
            for bi, second in enumerate(group):
                p = len(original[id(first)].keys() ^ original[id(second)].keys())
                equal = brute_iso(first, second)
                assert isomorphic(first, second) == equal
                expected = max(p, int(not equal))
                assert distance(first, second) == expected
                multiplicities = sum(
                    abs(original[id(first)][key] - original[id(second)][key])
                    for key in original[id(first)]
                )
                capped = p or max(int(not equal), min(2, multiplicities))
                assert distance(first, second, use_multiplicities=True) == capped
                minimal[ai, bi] = expected
                refined[ai, bi] = capped
                checked += 1
        small = [i for i, network in enumerate(group) if len(network.order) <= 4]
        for i, j, k in product(small, repeat=3):
            assert minimal[i, j] <= minimal[i, k] + minimal[k, j]
            assert refined[i, j] <= refined[i, k] + refined[k, j]
            triangles += 1
    print(json.dumps({"networks": len(networks), "exact_pair_checks": checked,
                      "ordered_triangles_checked": triangles, "explicit_examples": direct_examples()},
                     indent=2))


if __name__ == "__main__":
    main()
