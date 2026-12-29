"""Reference row crossover and finite tests on synthetic HMMs."""

from collections import deque
from fractions import Fraction
from itertools import combinations, product
from random import Random


def row_children(first, second, use_second):
    """Copy raw rows, before evaluating the normalized copies."""
    children = ([], [])
    for a, b, select_second in zip(first, second, use_second, strict=True):
        x, y = (b, a) if select_second else (a, b)
        children[0].append(x)
        children[1].append(y)
    return tuple(children[0]), tuple(children[1])


def uniform_children(first, second, rng):
    return row_children(first, second, (rng.getrandbits(1) for _ in first))


def npoint_children(first, second, n, rng):
    boundaries = set(rng.sample(range(1, len(first)), n))
    select_second = bool(rng.getrandbits(1))
    mask = []
    for index in range(len(first)):
        if index in boundaries:
            select_second = not select_second
        mask.append(select_second)
    return row_children(first, second, mask)


def normalize(rows):
    normalized = []
    for row in rows:
        total = sum(row)
        normalized.append(tuple(Fraction(value) / total for value in row))
    return tuple(normalized)


def reachable(support, start):
    seen = {start}
    pending = [start]
    while pending:
        state = pending.pop()
        for successor in support[state]:
            if successor not in seen:
                seen.add(successor)
                pending.append(successor)
    return seen


def proper(rows, start, terminal):
    """Independent finite-state criterion for one mask."""
    stopped = tuple(frozenset() if state == terminal else row for state, row in enumerate(rows))
    return all(terminal in reachable(stopped, state) for state in reachable(stopped, start))


def trap_and_counterexample(first, second, start, terminal):
    """Return the greatest trap and, if reachable, a nonterminating mask.

    The two arguments contain indexed sets of positive outgoing edges.
    Outgoing entries at the terminal are ignored.
    """
    n = len(first)
    predecessors = [[] for _ in range(n)]
    for parent, rows in enumerate((first, second)):
        for state, row in enumerate(rows):
            if state == terminal:
                continue
            for destination in row:
                predecessors[destination].append((state, parent))

    outside = [False] * n
    flags = [[False, False] for _ in range(n)]
    outside[terminal] = True
    queue = deque([terminal])
    while queue:
        state = queue.popleft()
        for predecessor, parent in predecessors[state]:
            flags[predecessor][parent] = True
            if not outside[predecessor] and all(flags[predecessor]):
                outside[predecessor] = True
                queue.append(predecessor)

    trap = frozenset(state for state in range(n) if not outside[state])
    queue = deque([start])
    previous = {start: None}
    while queue:
        state = queue.popleft()
        if state in trap:
            mask = [False] * n
            for trapped in trap:
                mask[trapped] = flags[trapped][0]
            while previous[state] is not None:
                source, parent = previous[state]
                mask[source] = bool(parent)
                state = source
            return trap, tuple(mask)
        if state == terminal:
            continue
        for parent, rows in enumerate((first, second)):
            for successor in rows[state]:
                if successor not in previous:
                    previous[successor] = state, parent
                    queue.append(successor)
    return trap, None


def subsets(items):
    return (frozenset(elements) for count in range(len(items) + 1)
            for elements in combinations(items, count))


def check_support_pair(first, second, terminal):
    n = len(first)
    traps = [candidate for candidate in subsets([s for s in range(n) if s != terminal])
             if all(first[s] <= candidate or second[s] <= candidate for s in candidate)]
    expected_trap = frozenset().union(*traps)
    children = [row_children(first, second, mask)[0] for mask in product((False, True), repeat=n)]
    for start in range(n):
        trap, counterexample = trap_and_counterexample(first, second, start, terminal)
        assert trap == expected_trap
        assert (counterexample is None) == all(proper(child, start, terminal) for child in children)
        if counterexample is not None:
            child = row_children(first, second, counterexample)[0]
            assert not proper(child, start, terminal)
    return n


def main():
    rng = Random(20261202)
    support_checks = 0
    all_rows = [row for row in subsets(range(3)) if row]
    tables = [a + (frozenset(),) for a in product(all_rows, repeat=2)]
    for first, second in product(tables, repeat=2):
        support_checks += check_support_pair(first, second, 2)
    for _ in range(180):
        n = rng.randrange(4, 9)
        parents = []
        for _ in range(2):
            rows = []
            for _ in range(n - 1):
                row = frozenset(s for s in range(n) if rng.random() < 0.3)
                rows.append(row or frozenset({rng.randrange(n)}))
            parents.append(tuple(rows) + (frozenset(),))
        support_checks += check_support_pair(*parents, n - 1)

    bounds_checks = 0
    for _ in range(300):
        widths = [rng.randrange(1, 8) for _ in range(rng.randrange(1, 9))]
        parents = []
        for _ in range(2):
            rows = []
            for width in widths:
                row = [Fraction(rng.randrange(9), 8) for _ in range(width)]
                if not any(row):
                    row[0] = Fraction(1, 8)
                rows.append(tuple(row))
            parents.append(rows)
        first, second = parents
        masks = list(product((False, True), repeat=len(widths)))
        for mask in masks:
            children = row_children(first, second, mask)
            for child in children:
                assert all(0 <= x <= 1 for row in child for x in row)
            assert tuple(normalize(c) for c in children) == row_children(
                normalize(first), normalize(second), mask)
            bounds_checks += 1
        for children in (uniform_children(first, second, rng),
                         npoint_children(first, second, rng.randrange(len(widths)), rng)):
            assert any(children == row_children(first, second, mask) for mask in masks)

    parent = ((Fraction(1, 4), Fraction(1, 4)),)
    other = ((Fraction(1, 2), Fraction(1, 2)),)
    assert normalize(((parent[0][0], other[0][1]),)) != normalize(parent)
    first = (frozenset({1}), frozenset({2}), frozenset())
    second = (frozenset({2}), frozenset({1}), frozenset())
    assert proper(first, 0, 2) and proper(second, 0, 2)
    assert trap_and_counterexample(first, second, 0, 2) == (frozenset({0, 1}), (False, True, False))
    print(f"Checked {bounds_checks:,} row masks and {support_checks:,} parent-pair/start combinations")


if __name__ == '__main__':
    main()
