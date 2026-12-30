"""Independent switching enumeration, cut tests and recovery experiments."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random

from distances import balance_splits, clock_splits

STAR = [
    (0, 1, 1),
    (1, 2, 1),
    (1, 3, 1),
    (3, 4, 1),
    (2, 4, 1),
    (4, 5, 1),
    (5, 6, 1),
    (0, 6, 1),
    (3, 7, 1),
    (5, 8, 3),
    (2, 9, 1),
    (6, 10, 4),
]
RESOLVED = [
    (0, 1, 2),
    (1, 2, 1),
    (2, 3, 1),
    (3, 4, 3),
    (1, 4, 1),
    (2, 5, 1),
    (3, 6, 3),
    (0, 6, 3),
    (5, 7, 2),
    (4, 8, 1),
    (5, 9, 2),
    (6, 10, 1),
]


def cut_splits(arcs, labels):
    result = set()
    universe = frozenset(labels)
    for edge in arcs:
        u, v = edge
        seen = {u}
        stack = [u]
        while stack:
            x = stack.pop()
            for a, b in arcs:
                if (a, b) == edge or x not in (a, b):
                    continue
                y = b if a == x else a
                if y not in seen:
                    stack.append(y)
                    seen.add(y)
        if v in seen:
            continue
        left = universe & seen
        right = universe - left
        if left and right:
            result.add(frozenset((left, right)))
    return result


def distributions(arcs, lengths, labels, probabilities):
    """Select one incoming arc per nonroot vertex, then follow root paths."""
    parents = defaultdict(list)
    for a, b in arcs:
        parents[b].append((a, probabilities.get((a, b), Q(1))))
    assert all(sum(p for a, p in row) == 1 for row in parents.values())
    result = {frozenset(pair): Counter() for pair in combinations(labels, 2)}
    for choices in product(*parents.values()):
        parent = {b: v[0] for b, v in zip(parents, choices)}
        prob = prod(w for a, w in choices)
        ancestry = {}
        for leaf in labels:
            x = leaf
            used = set()
            while x in parent:
                assert (parent[x], x) not in used
                used.add((parent[x], x))
                x = parent[x]
            assert x == 0
            ancestry[leaf] = used
        for pair, counts in result.items():
            a, b = pair
            length = sum(lengths[edge] for edge in ancestry[a] ^ ancestry[b])
            counts[length] += prob
    assert all(sum(row.values()) == 1 for row in result.values())
    return result


def binary_example():
    def law(table, other_parent, prob):
        arcs = [(a, b) for a, b, d in table]
        lengths = {(a, b): d for a, b, d in table}
        assert len(set(arcs)) == len(arcs)
        assert all(a < b and lengths[a, b] > 0 for a, b in arcs)
        for v in range(11):
            degrees = sum(b == v for a, b in arcs), sum(a == v for a, b in arcs)
            expected = (0, 2) if v == 0 else (1, 0) if v >= 7 else (2, 1) if v in (4, 6) else (1, 2)
            assert degrees == expected
        labels = range(7, 11)
        probs = {(3, 4): Q(1, 2), (other_parent, 4): Q(1, 2), (arcs[6][0], 6): prob, (0, 6): 1 - prob}
        return cut_splits(arcs, labels), distributions(arcs, lengths, labels, probs)

    star, data = law(STAR, 2, Q(4, 5))
    resolved, other = law(RESOLVED, 1, Q(3, 5))
    assert data == other
    target = frozenset([frozenset([7, 9]), frozenset([8, 10])])
    assert target not in star and resolved == star | {target}
    expected = [
        {6: 5, 8: 5},
        {4: 10},
        {8: 6, 10: 4},
        {6: 5, 8: 5},
        {8: 8, 12: 2},
        {8: 6, 10: 4},
    ]
    for pair, row in zip(combinations(range(7, 11), 2), expected):
        assert data[frozenset(pair)] == {x: Q(p, 10) for x, p in row.items()}
    assert balance_splits(range(7, 11), data) == resolved


def random_dag(rng, n, r):
    """Generate a ranked rooted binary DAG by tracking unfilled child slots."""
    while True:
        slots = [0, 0]
        kinds = [1] * (n + r - 2) + [2] * r
        rng.shuffle(kinds)
        arcs = []
        for v, count in enumerate(kinds + [1] * n, 1):
            if len(set(slots)) < count:
                break
            first = rng.choice(slots)
            slots.remove(first)
            arcs.append((first, v))
            if count == 2:
                second = rng.choice([x for x in slots if x != first])
                slots.remove(second)
                arcs.append((second, v))
            if v <= len(kinds):
                slots.extend([v] * (3 - count))
        else:
            assert not slots
            return arcs, list(range(len(kinds) + 1, len(kinds) + n + 1))


def test_decoders():
    rng = Random(97371)
    for n, r in product(range(3, 9), range(5)):
        arcs, labels = random_dag(rng, n, r)
        parents = Counter(b for a, b in arcs)
        probs = {e: Q(1, parents[e[1]]) for e in arcs}
        target = cut_splits(arcs, labels)
        height = {x: 0 for x in labels}
        for x in range(min(labels) - 1, -1, -1):
            height[x] = max(height[y] for a, y in arcs if a == x) + rng.randint(1, 3)
        for clock in (False, True):
            if clock:
                lengths = {(a, b): height[a] - height[b] for a, b in arcs}
                solve = clock_splits
            else:
                lengths = {e: 1 if e[1] in labels else (2 * n + 1) * 3**i for i, e in enumerate(arcs)}
                solve = balance_splits
            data = distributions(arcs, lengths, labels, probs)
            rng.shuffle(labels)
            assert solve(labels, data) == target
            eps = Q(1, 32)
            noisy = {
                pair: [x + sign * eps for x in row for sign in (-1, 0, 1, 1)]
                for pair, row in data.items()
            }
            assert solve(labels, noisy, eps) == target


def main():
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    binary_example()
    test_decoders()
    print("PASS weighted distance collision, cut enumeration, exact and noisy split recovery")


if __name__ == "__main__":
    main()
