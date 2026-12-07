"""Independent reachability checks for native intervals and cluster multiplicities."""

from collections import Counter
from fractions import Fraction
from itertools import product

from distance import distance, encode
from direct import direct_distance


def reachable_leaves(children, labels, source):
    stack = [source]
    seen = set()
    leaves = set()
    while stack:
        v = stack.pop()
        if v in seen:
            continue
        seen.add(v)
        if v in labels:
            leaves.add(labels[v])
        stack.extend(children[v])
    return frozenset(leaves)


def check_rows(network):
    children, labels = network
    order, rows = encode(children, labels)
    assert set(order) == set(labels.values())
    assert len(rows) == len(children)
    for v, row in enumerate(rows):
        previous_end = -1
        for left, right in row:
            assert previous_end < left < right <= len(order)
            previous_end = right
        actual = frozenset(order[i] for a, b in row for i in range(a, b))
        assert actual == reachable_leaves(children, labels, v)


def exhaustive_dags(size):
    # In topological order, each nonroot vertex must have a predecessor.
    for predecessor_masks in product(*(range(1, 1 << v) for v in range(1, size))):
        children = [[] for _ in range(size)]
        for target, mask in enumerate(predecessor_masks, 1):
            for source in range(target):
                if mask >> source & 1:
                    children[source].append(target)
        labels = {v: 3 * v + 7 for v, row in enumerate(children) if not row}
        yield children, labels


def expected_rf(first, second):
    def clusters(network):
        children, labels = network
        return Counter(reachable_leaves(children, labels, v) for v in range(len(children)))
    a, b = clusters(first), clusters(second)
    return Fraction(sum((a-b).values()) + sum((b-a).values()), 2)


def structured_cases():
    # Two reticulate blocks share a vertex on a root-to-tip path.
    consecutive = [[1, 2], [3, 4], [3, 5], [6, 7], [], [],
                   [8, 9], [8, 10], [11], [], [], []]
    # A hybrid has three parents in one block, with a strict descendant block.
    nonbinary = [[1, 2, 3], [4, 5], [4, 6], [4, 7], [8], [], [], [], []]
    star = [list(range(1, 4097))] + [[] for _ in range(4096)]
    chain = [[v + 1] for v in range(1500)] + [[]]
    three = [[1, 4], [2, 3], [], [], []]
    first = three, {2: 'a', 3: 'b', 4: 'c'}
    second = three, {2: 'a', 3: 'c', 4: 'b'}
    assert distance(first, second) == 1
    repeat = ([[1], [2], []], {2: 'a'})
    singleton = ([[]], {0: 'a'})
    assert distance(repeat, singleton) == 1
    examples = [first, second, repeat, singleton]
    for children in (consecutive, nonbinary, star, chain):
        labels = {v: 5 * v + 11 for v, row in enumerate(children) if not row}
        network = children, labels
        check_rows(network)
        if len(children) < 20:
            examples.append(network)
    for left in examples:
        for right in examples:
            assert distance(left, right) == direct_distance(left, right) == expected_rf(left, right)


if __name__ == '__main__':
    for graph in exhaustive_dags(6):
        check_rows(graph)
    structured_cases()
    print('Native interval rows and multiset distances agree with explicit reachability.')
