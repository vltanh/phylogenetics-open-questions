"""Compare literal graph scoring, exact refinement, and hardness instances."""

from itertools import combinations
from random import Random

from refine import (
    Block, Interface, alignments, independent_set_instance, links,
    realize_subset, refine, rethread,
)


def literal_partition(vertices, equalities):
    adjacent = {x: set() for x in vertices}
    for x, y in equalities:
        adjacent[x].add(y)
        adjacent[y].add(x)
    labels = {}
    for root in sorted(vertices):
        if root in labels:
            continue
        queue = [root]
        labels[root] = root
        while queue:
            for y in adjacent[queue.pop()]:
                if y not in labels:
                    labels[y] = root
                    queue.append(y)
    return labels


def literal_score(vertices, equalities, weights):
    label = literal_partition(vertices, equalities)
    return sum(value for (a, b), value in weights.items() if label[a] == label[b])


def verify_interfaces():
    rng = Random(23445)
    vertices = tuple(range(8))
    windows = ((0, 1), (2, 3), (4,))
    pairs = tuple(combinations(vertices, 2))
    candidates = tuple(alignments(windows))
    injective = 0
    for i in range(220):
        if i % 2:
            exterior = [(rng.randrange(5), 5)] + rng.sample(((6, 7),), rng.randrange(2))
        else:
            exterior = rng.sample(pairs, rng.randrange(5))
        weights = {pair: rng.randrange(-4, 5) for pair in rng.sample(pairs, 12)}
        interface = Interface(vertices, exterior, windows, weights)
        baseline = literal_score(vertices, exterior, weights)
        gains = []
        for candidate in candidates:
            gain = literal_score(vertices, (*exterior, *links(candidate)), weights) - baseline
            assert interface.gain(candidate) == gain
            if interface.injective:
                assert sum(map(interface.column_gain, candidate)) == gain
            gains.append(gain)
        if interface.injective:
            injective += 1
        assert interface.gain(interface.align(windows)) == max(gains)
    return len(candidates) * 220, injective


def verify_hardness():
    cases = 0
    for n in range(1, 5):
        possible = tuple(combinations(range(n), 2))
        subsets = [set(xs) for i in range(n+1) for xs in combinations(range(n), i)]
        for graph in range(1 << len(possible)):
            edges = tuple(edge for i, edge in enumerate(possible) if graph & (1 << i))
            rows, base, weights, old = independent_set_instance(n, edges)
            vertices = sum(rows, ())
            interface = Interface(vertices, base, rows, weights)
            expected = max(len(subset) for subset in subsets
                           if all(a not in subset or b not in subset for a, b in edges))
            seen = []
            for subset in subsets:
                columns = realize_subset(rows, subset)
                Block(rows, columns)
                penalties = sum(a in subset and b in subset for a, b in edges)
                assert interface.gain(columns) == len(subset) - (n+1)*penalties
                seen.append(interface.gain(columns))
            assert max(seen) == expected
            old_labels = literal_partition(vertices, (*base, *links(old.columns)))
            assert {tuple(old_labels[x] for x in row) for row in rows} == {(0, 1)}
            assert len(set(old_labels.values())) == 2
            if n <= 2:
                assert interface.gain(interface.align(rows)) == expected
            cases += 1
    return cases


def verify_batch_and_sweep():
    vertices = tuple(range(4))
    first, second = ((0, 2),), ((1, 3),)
    weights = {(0, 2): 1, (1, 3): 1, (2, 3): -3}
    assert literal_score(vertices, first, weights) == 1
    assert literal_score(vertices, second, weights) == 1
    assert literal_score(vertices, (*first, *second), weights) == 2
    exterior = ((0, 1),)
    assert literal_score(vertices, (*exterior, *first), weights) == 1
    assert literal_score(vertices, (*exterior, *second), weights) == 1
    assert literal_score(vertices, (*exterior, *first, *second), weights) == -1

    rows = ((0, 1), (2, 3), (4, 5))
    windows = (((0, 1), (2, 3)), ((0, 1), (4, 5)), ((2, 3), (4, 5)))
    old = tuple(Block(window, tuple((x,) for x in sum(window, ()))) for window in windows)
    weights = {(0, 2): 2, (0, 4): 3, (1, 5): 3, (2, 4): 2, (3, 5): -4}
    blocks, history, threaded = refine(rows, (), old, weights)
    labels = literal_partition(sum(rows, ()), tuple(pair for block in blocks
                                                   for pair in links(block.columns)))
    assert all(a < b for a, b in zip(history, history[1:]))
    assert threaded == tuple(rethread(rows, labels))
    for i, block in enumerate(blocks):
        fixed = tuple(pair for j, other in enumerate(blocks) if j != i
                      for pair in links(other.columns))
        assert max(literal_score(sum(rows, ()), (*fixed, *links(c)), weights)
                   for c in alignments(block.windows)) == history[-1]
    return history


if __name__ == "__main__":
    compared, injective = verify_interfaces()
    cases = verify_hardness()
    history = verify_batch_and_sweep()
    print(f"Compared {compared:,} candidate scores; {injective} instances used the exact column DP.")
    print(f"Validated the independent-set construction on all {cases} graphs with 1 to 4 vertices.")
    print(f"Certified an overlapping-window sweep with scores {history} and verified its final local optimum.")
    print("Checked a batch with separate gains +1 and +1 whose combined gain is -1.")
