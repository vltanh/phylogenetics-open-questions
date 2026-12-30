"""Exercise the constructive paths and compare greedy schedules by graph isomorphism."""

from collections import defaultdict
from functools import cache
from random import Random

from traverse import (bridge, first_events, guide, monotone_path, next_move,
                      singletons, spine, successors)
from unranked import capacity, network, schedules
from verify import by_tier, cached_successors


def topology_key(graph, budget):
    """Canonical vertex names from directed arcs and the leaf labels alone."""
    root, leaves, arcs = graph
    above, below = defaultdict(set), defaultdict(set)
    nodes = {root, *leaves}
    for a, b in arcs:
        assert a != b and b not in below[a]
        above[b].add(a)
        below[a].add(b)
        nodes.update((a, b))

    @cache
    def descendants(a):
        if a in leaves:
            return frozenset([leaves.index(a)])
        return frozenset().union(*(descendants(b) for b in below[a]))

    @cache
    def incoming(a):
        if len(above[a]) < 2:
            return frozenset([descendants(a)])
        return frozenset().union(*(incoming(b) for b in above[a]))

    assert descendants(root) == frozenset(range(len(leaves)))
    assert sum(len(above[a]) == 2 for a in nodes) == budget
    names = {}
    for a in nodes:
        if a == root:
            assert not above[a]
        if a in leaves:
            assert len(above[a]) == int(a != root) and not below[a]
        elif len(above[a]) == 2:
            assert len(below[a]) == 1
        else:
            assert len(above[a]) == int(a != root) and len(below[a]) == 2
            assert any(len(above[b]) == 1 for b in below[a])
        names[a] = (len(above[a]), descendants(a), incoming(a))
    assert len(set(names.values())) == len(nodes)
    return frozenset((names[a], names[b]) for a, b in arcs)


def check_unranked():
    for n in range(1, 6):
        for limit in sorted({0, 1, max(0, n - 2)}):
            for k in range(capacity(n, limit) + 1):
                all_keys = {topology_key(network(n, word), k)
                            for word in schedules(n, k, limit, greedy=False)}
                assert all_keys
                for word in schedules(n, k, limit):
                    all_keys.remove(topology_key(network(n, word), k))
                assert not all_keys, (n, k, limit)
    for n in range(1, 7):
        total = 1
        for i in range(2, n + 1):
            total *= 2 * i - 3
        assert sum(1 for _ in schedules(n, 0, 0)) == total


def rank_move(left, right):
    assert len(left) == len(right) and left[0] == right[0] and left[-1] == right[-1]
    i, = [i for i, (x, y) in enumerate(zip(left, right)) if x != y]
    delta = 0
    for j in (i - 1, i):
        delta += dict(cached_successors(right[j]))[right[j + 1]]
        delta -= dict(cached_successors(left[j]))[left[j + 1]]
    return delta


def check_guides():
    rand = Random(947)
    for n in range(2, 9):
        order = singletons(n)
        for k in range(n - 1):
            for arms, pivot in first_events(order, k):
                _, path = bridge(order, k, arms, pivot)
                for left, right in zip(path, path[1:]):
                    assert rank_move(left, right) == 0
            if n <= 6:
                assert set(guide(order, k)[0]) == {
                    f for f, e in successors(order).items() if 0 <= k - e <= max(0, n - 3)
                }
        if n > 5:
            continue
        tiers = by_tier(n)
        for k, chains in tiers.items():
            target = rand.choice(chains)
            levels = {target: 0}
            for source in chains:
                path = []
                cursor = source
                while cursor not in levels:
                    assert cursor not in path
                    path.append(cursor)
                    following = next_move(cursor, target, k)
                    assert rank_move(cursor, following) == 0
                    cursor = following
                for x in reversed(path):
                    levels[x] = levels[cursor] + 1
                    cursor = x
            assert len(levels) == len(chains)
            assert max(levels.values()) <= 22 * n * (n + 1)
            for j, others in tiers.items():
                path = list(monotone_path(rand.choice(others), target))
                assert len(path) - 1 <= 22 * n * (n + 1) + abs(k - j)
                deltas = [rank_move(l, r) for l, r in zip(path, path[1:])]
                assert sum(deltas) == k - j and sum(map(abs, deltas)) == abs(k - j)
            for split in range(n - 1):
                a, b, *tail = order
                early = tuple(tail[:split])
                late = tuple(tail[split:])
                x = spine((a, b) + early + late, k)
                y = spine((a, b) + late + early, k)
                visits = lambda c: sum(len(set(f).intersection(early)) for f in c)
                assert visits(y) - visits(x) >= len(early) * len(late)
        cached_successors.cache_clear()


if __name__ == "__main__":
    check_guides()
    check_unranked()
    print("Bridges, bounded parent, tier changes, lower witnesses and unranked graphs passed.")
