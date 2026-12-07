from collections import deque
from fractions import Fraction
from itertools import combinations
from random import Random

from weighted_paths import Groups, choose


def graph_of(n, edges):
    graph = [[] for _ in range(n)]
    for a, b in edges:
        graph[a].append(b)
        graph[b].append(a)
    return graph


def path_mask(graph, a, b):
    queue = deque([(a, -1, 0)])
    while queue:
        v, p, mask = queue.popleft()
        mask |= 1 << v
        if v == b:
            return mask
        queue.extend((w, v, mask) for w in graph[v] if w != p)
    raise AssertionError("Disconnected graph")


def reference(n, edges, requests):
    graph = graph_of(n, edges)
    scores = {0: 0}
    for a, b, weight in requests:
        mask = path_mask(graph, a, b)
        for used, score in list(scores.items()):
            if mask & used:
                continue
            combined = mask | used
            scores[combined] = max(scores.get(combined, 0), score + weight)
    return max(scores.values())


def assert_solution(n, edges, requests, root, expected):
    score, picked, prices = choose(n, edges, requests, root)
    assert score == expected == sum(w for _, _, w in picked)
    used = 0
    graph = graph_of(n, edges)
    assert sum(prices) == expected and all(price >= 0 for price in prices)
    for a, b, weight in requests:
        path = path_mask(graph, a, b)
        assert sum(p for i, p in enumerate(prices) if path & (1 << i)) >= weight
    for a, b, weight in picked:
        assert (a, b, weight) in requests
        path = path_mask(graph, a, b)
        assert not (used & path)
        used |= path


def test():
    assert choose(1, [], []) == (0, [], [0])
    rng = Random(270576)
    scenarios = 0
    points = 0
    for n in range(2, 17):
        for _ in range(40):
            edges = [(v, rng.randrange(v)) for v in range(1, n)]
            graph = graph_of(n, edges)
            leaves = [v for v, ns in enumerate(graph) if len(ns) == 1]
            terminals = leaves if rng.randrange(2) else range(n)
            pairs = list(combinations(terminals, 2))
            rng.shuffle(pairs)
            requests = [(a, b, Fraction(rng.randint(-6, 12), rng.randint(1, 5)))
                        for a, b in pairs[:rng.randrange(min(15, len(pairs)) + 1)]]
            if requests and rng.randrange(5) == 0:
                a, b, weight = requests[0]
                requests.append((b, a, weight + 1))
            expected = reference(n, edges, requests)
            for root in (0, leaves[-1], rng.randrange(n)):
                assert_solution(n, edges, requests, root, expected)
                scenarios += 1

            groups = Groups(n)
            model = [set([u]) for u in range(n)]
            values = [0] * n
            for _ in range(10):
                a, b = rng.randrange(n), rng.randrange(n)
                if a == b:
                    step = rng.randrange(-20, 20)
                    groups.advance(a, step)
                    for x in model[a]:
                        values[x] += step
                else:
                    groups.merge(a, b)
                    union = model[a] | model[b]
                    for x in union:
                        model[x] = union
                assert [groups.value(v) for v in range(n)] == values
                points += n

    # At a degree-four center, edge-disjoint paths need not be vertex-disjoint.
    edges = [(0, x) for x in range(1, 5)]
    requests = [(1, 2, 7), (3, 4, 8)]
    assert_solution(5, edges, requests, 0, 8)
    assert not ((path_mask(graph_of(5, edges), 1, 2) & path_mask(graph_of(5, edges), 3, 4))
                == 0)
    print(f"{scenarios} exhaustive solver comparisons and {points:,} potential invariants")


def dense_cherries(pair_count):
    # Cherries grow on a binary caterpillar. Their paths are disjoint.
    edges = [(i, i + 1) for i in range(pair_count - 1)]
    leaves = list(range(2 * pair_count, 4 * pair_count))
    for i in range(pair_count):
        edges.extend([(i, pair_count + i), (pair_count + i, leaves[2 * i]),
                      (pair_count + i, leaves[2 * i + 1])])
    requests = [(a, b, 10 if (a - leaves[0]) // 2 == (b - leaves[0]) // 2 else 1)
                for a, b in combinations(leaves, 2)]
    score, selected, _ = choose(4 * pair_count, edges, requests)
    assert score == 10 * pair_count and len(selected) == pair_count
    print(f"{len(leaves):,} leaves, {len(requests):,} requests, {len(selected):,} selected")


if __name__ == "__main__":
    test()
    dense_cherries(350)
