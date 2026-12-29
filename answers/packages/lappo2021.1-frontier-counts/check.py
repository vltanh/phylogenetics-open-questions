"""Compare forest counts with an explicit state graph of allowable gene-lineage mergers."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import factorial, prod


@cache
def trees(labels):
    if len(labels) == 1:
        return (next(iter(labels)),)
    anchor = min(labels)
    return tuple((a, b) for n in range(len(labels)-1)
                 for extra in combinations(sorted(labels-{anchor}), n)
                 for left in (frozenset(extra) | {anchor},)
                 for a in trees(left) for b in trees(labels-left))


@cache
def leaves(tree):
    return frozenset({tree}) if isinstance(tree, int) else leaves(tree[0]) | leaves(tree[1])


def internals(tree):
    if isinstance(tree, tuple):
        yield tree
        for child in tree:
            yield from internals(child)


def pure(tree, side):
    if leaves(tree) <= side:
        yield tree
    elif isinstance(tree, tuple):
        for child in tree:
            yield from pure(child, side)


def fronts(tree):
    return 1 if isinstance(tree, int) else 1 + fronts(tree[0])*fronts(tree[1])


def hooks(events):
    return factorial(len(events)) // prod(sum(leaves(v) <= leaves(w) for v in events)
                                          for w in events)


def check(tree, side):
    all_leaves = leaves(tree)
    parts = [*pure(tree, side), *pure(tree, all_leaves-side)]
    events = frozenset(g for t in parts for g in internals(t))
    visits = Counter()
    current_path = []

    def walk(front):
        current_path.append(front)
        next_steps = [g for g in internals(tree) if set(g) <= front
                      and (leaves(g) <= side or leaves(g).isdisjoint(side))]
        if not next_steps:
            visits.update(current_path)
        for g in next_steps:
            walk((front - set(g)) | {g})
        current_path.pop()

    walk(all_leaves)
    assert prod(fronts(t) for t in parts) == len(visits)
    assert hooks(events) == visits[all_leaves]
    for front, tally in visits.items():
        done = frozenset(g for t in front for g in internals(t))
        assert hooks(done)*hooks(events-done) == tally
    return len(visits)


def all_ideals(n, edges):
    return sum(all(not mask >> b & 1 or mask >> a & 1 for a, b in edges)
               for mask in range(1 << n))


if __name__ == '__main__':
    pairs = 0
    for size in range(2, 6):
        labels = frozenset(range(size))
        candidates = trees(labels)
        for s in range(1, size):
            for side_tuple in combinations(range(1, size), s):
                side = frozenset(side_tuple)
                other = labels - side
                counts = {g: check(g, side) for g in candidates}
                max_a = max(map(fronts, trees(side)))
                max_b = max(map(fronts, trees(other)))
                expected = {g for g in candidates if {leaves(c) for c in g} == {side, other}
                            and fronts(g[0])*fronts(g[1]) == max_a*max_b}
                assert max(counts.values()) == max_a*max_b
                assert {g for g in counts if counts[g] == max(counts.values())} == expected
                pairs += len(counts)
    for m in range(2, 6):
        possible = list(combinations(range(m), 2))
        for bits in range(1 << len(possible)):
            edges = [e for i, e in enumerate(possible) if bits >> i & 1]
            tail = list(range(m, 2*m-2))
            augmented = edges + [(v, t) for t in tail for v in range(m)] + list(zip(tail, tail[1:]))
            assert all_ideals(2*m-2, augmented) == all_ideals(m, edges) + m-2
    print(f'Passed {pairs} labelled gene-tree/root-split cases and counting reductions for m≤5.')
