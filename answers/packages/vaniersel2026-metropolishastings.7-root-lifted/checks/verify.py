"""Verify fixed-tier repairs and the two-leaf boundary construction."""

from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tiers import Network, parallel_score, repair


def caterpillar(n):
    leaves = {f"x{i}": i + 1 for i in range(n)}
    internal = list(range(n + 1, 2 * n))
    arcs = [(0, internal[0])]
    for i, parent in enumerate(internal):
        arcs.append((parent, i + 1))
        arcs.append((parent, internal[i + 1] if i + 1 < len(internal) else n))
    return Network(0, leaves, tuple(arcs))


def add_reticulation(graph, donor, recipient):
    if not (0 <= donor < len(graph.arcs) and 0 <= recipient < len(graph.arcs)):
        raise ValueError("Invalid arc occurrence")
    u, v = graph.arcs[donor]
    a, b = graph.arcs[recipient]
    fresh = max(max(arc) for arc in graph.arcs) + 1
    arcs = [arc for i, arc in enumerate(graph.arcs) if i not in {donor, recipient}]
    if donor == recipient:
        arcs.extend(((u, fresh), (fresh, fresh + 1), (fresh, fresh + 1), (fresh + 1, v)))
    else:
        arcs.extend(((u, fresh), (fresh, v), (a, fresh + 1), (fresh, fresh + 1), (fresh + 1, b)))
    result = Network(graph.root, graph.leaves, tuple(arcs))
    result.validate()
    return result


def check_repair(initial):
    r = initial.validate()
    path = repair(initial)
    assert len(path) - 1 <= len(initial.parallel()) + 1
    assert len(path) - 1 <= r + 1
    assert not path[-1].parallel()
    assert parallel_score(path[-1].project()) <= 1
    for graph in path:
        assert graph.validate() == r and graph.leaves == initial.leaves
        _, incoming = graph.incident()
        assert set(vertex for vertex, children in incoming.items() if not children) == set(initial.leaves.values())
    for before, after in zip(path, path[1:]):
        a, b = Counter(before.project()), Counter(after.project())
        assert sum((a - b).values()) + sum((b - a).values()) <= 16
        assert abs(parallel_score(before.project()) - parallel_score(after.project())) <= 16
    return len(path) - 1


def minimal_exception():
    leaf_a, leaf_b = 1, 2
    graph = Network(0, {"x0": leaf_a, "x1": leaf_b},
                    ((0, 3), (3, 4), (3, 5), (4, 5), (4, leaf_a), (5, leaf_b)))
    left = graph.tail_transfer((4, leaf_a), (0, 3))
    (_, upper), = [arc for arc in left.arcs if arc[0] == 0]
    right = left.tail_transfer((upper, leaf_a), (5, leaf_b))
    (_, branch), = [arc for arc in right.arcs if arc[0] == 5]
    bottom = right.tail_transfer((branch, leaf_b), (0, 3))
    path = repair(bottom)
    end = path[-1]
    assert not end.parallel() and end.validate() == 1
    assert (5, leaf_a) in end.arcs
    assert len(path) == 2
    return 4


def one_leaf_tiers():
    tree = Network(0, {"x": 1}, ((0, 1),))
    assert tree.project() == ()
    single = add_reticulation(tree, 0, 0)
    assert parallel_score(single.project()) == 1
    current = single
    count = 0
    for r in range(2, 18):
        stem = next(i for i, (u, _) in enumerate(current.arcs) if u == current.root)
        current = add_reticulation(current, stem, stem)
        assert current.validate() == r and parallel_score(current.project()) == r
        assert check_repair(current) <= r + 1
        count += 1
    return count


def main():
    exact = []
    for n in (2, 3):
        tree = caterpillar(n)
        for i, j in product(range(len(tree.arcs)), repeat=2):
            try:
                first = add_reticulation(tree, i, j)
            except ValueError:
                continue
            exact.append(check_repair(first))
            for left, right in product(range(len(first.arcs)), repeat=2):
                try:
                    second = add_reticulation(first, left, right)
                except ValueError:
                    continue
                exact.append(check_repair(second))
    rng = Random(7071)
    random_trials = []
    for trial in range(72):
        n = rng.randint(2, 20)
        r = rng.randint(1, 32)
        graph = caterpillar(n)
        for _ in range(r):
            while True:
                i = rng.randrange(len(graph.arcs))
                j = i if rng.randrange(2) else rng.randrange(len(graph.arcs))
                try:
                    graph = add_reticulation(graph, i, j)
                    break
                except ValueError:
                    continue
        random_trials.append((r, check_repair(graph)))
    spine = caterpillar(4)
    defects = []
    for _ in range(40):
        stem = next(i for i, (u, _) in enumerate(spine.arcs) if u == spine.root)
        spine = add_reticulation(spine, stem, stem)
        defects.append(parallel_score(spine.project()))
    assert defects == list(range(1, 41))
    assert check_repair(spine) <= 41
    fixture = Network.load(json.loads((ROOT / "examples/three-parallels.json").read_text()))
    assert fixture.validate() == 3 and len(fixture.parallel()) == 3
    print(json.dumps({"small_arc_additions_checked": len(exact),
                      "random_fixed_tier_repairs": len(random_trials),
                      "maximum_random_reticulation_count": max(r for r, _ in random_trials),
                      "serial_defect_checks": len(defects),
                      "one_leaf_tiers_checked": one_leaf_tiers(),
                      "exceptional_two_leaf_transfers": minimal_exception()}, indent=2))


if __name__ == "__main__":
    main()
