"""Check exact counts and matching-tree lineage frontiers."""

from functools import cache
from itertools import combinations


def predecessors(size, edges):
    pred = [0] * size
    for before, after in edges:
        pred[after] |= 1 << before
    for mid in range(size):
        for after in range(size):
            if pred[after] & (1 << mid):
                pred[after] |= pred[mid]
    return pred


def count(size, edges, terminal=None):
    pred = predecessors(size, edges)
    if any(bits & (1 << event) for event, bits in enumerate(pred)):
        return 0
    down = [bits | (1 << event) for event, bits in enumerate(pred)]
    up = [
        sum(1 << after for after, bits in enumerate(down) if bits & (1 << event))
        for event in range(size)
    ]

    @cache
    def recurrence(remaining):
        if not remaining:
            return 1
        event = (remaining & -remaining).bit_length() - 1
        return recurrence(remaining & ~up[event]) + recurrence(remaining & ~down[event])

    remaining = (1 << size) - 1
    if terminal is not None:
        remaining &= ~(1 << terminal)
    return recurrence(remaining)


def direct_ideals(size, edges):
    return sum(
        all(not mask & (1 << after) or mask & (1 << before) for before, after in edges)
        for mask in range(1 << size)
    )


def frontier_count(cherries, comparisons):
    """Enumerate reachable active lineages on the binary cherry comb."""
    leaves = tuple((-index - 1, -cherries - index - 1) for index in range(cherries))
    scaffold = tuple(
        (0, 1) if index == 0 else (cherries + index - 1, index + 1)
        for index in range(cherries - 1)
    )
    children = leaves + scaffold
    root = len(children) - 1
    edges = [(child, parent) for parent, pair in enumerate(children) for child in pair if child >= 0]
    edges += list(comparisons)
    edges += [(cherry, merger) for cherry in range(cherries) for merger in range(cherries, root + 1)]
    requirements = [set() for _ in children]
    for before, after in edges:
        requirements[after].add(before)
    frontiers = set()

    def visit(active, completed):
        frontiers.add(frozenset(active))
        for merger, pair in enumerate(children[:-1]):
            if requirements[merger] <= completed and set(pair) <= active:
                visit(active.difference(pair) | {merger}, completed | {merger})

    visit(set(range(-2 * cherries, 0)), set())
    return len(frontiers), count(len(children), edges, terminal=root)


def main():
    assert count(0, []) == 1
    assert count(2, [(0, 1), (1, 0)], terminal=1) == 0
    assert count(1, [(0, 0)]) == 0
    assert count(3, [(0, 1), (1, 2)], terminal=2) == 3
    assert count(3, [(0, 1), (1, 2), (2, 0)], terminal=2) == 0
    for size in range(6):
        pairs = tuple(combinations(range(size), 2))
        for code in range(1 << len(pairs)):
            edges = [edge for bit, edge in enumerate(pairs) if code & (1 << bit)]
            expected = direct_ideals(size, edges)
            assert count(size, edges) == expected
            reverse_labels = [(size - before - 1, size - after - 1) for before, after in edges]
            assert count(size, reverse_labels) == expected
            if size >= 2:
                assert frontier_count(size, edges) == (expected + size - 2,) * 2
    print("Deletion recurrence and matching-tree lineage frontiers verified.")


if __name__ == "__main__":
    main()
