#!/usr/bin/env python3
"""Independent graph BFS, literal FindPath+, and exact compression checks."""
from collections import deque
from itertools import combinations
from random import Random
from dct_distance import distance, replay, MutableTree


def canonical(t):
    if isinstance(t, int):
        return t
    a, b = canonical(t[1]), canonical(t[2])
    return (t[0], a, b) if repr(a) < repr(b) else (t[0], b, a)


def info(t):
    data = []
    def go(s, parent=10**10000):
        if isinstance(s, int):
            return 1 << s
        h, a, b = s
        assert 0 < h < parent
        c = go(a, h) | go(b, h)
        data.append((c, h))
        return c
    go(t)
    assert len({h for c, h in data}) == len(data)
    return tuple(sorted(data))


def map_times(t, f):
    if isinstance(t, int):
        return t
    return (f(t[0]), map_times(t[1], f), map_times(t[2], f))


def neighbours(t, m):
    """Raw recursive implementation, independent of the distance engine."""
    out = set()
    times = {h for c, h in info(t)}
    for h in times:
        for k in (h - 1, h + 1):
            if 1 <= k <= m and k not in times:
                s = map_times(t, lambda x: k if x == h else x)
                try:
                    info(s)
                    out.add(canonical(s))
                except AssertionError:
                    pass
        if h + 1 in times:
            s = map_times(t, lambda x: h + 1 if x == h else h if x == h + 1 else x)
            try:
                info(s)
                out.add(canonical(s))
            except AssertionError:
                pass

    def nni(s):
        if isinstance(s, int):
            return []
        h, a, b = s
        ans = [(h, q, b) for q in nni(a)] + [(h, a, q) for q in nni(b)]
        for v, w in ((a, b), (b, a)):
            if not isinstance(v, int) and h == v[0] + 1:
                k, x, y = v
                ans.extend([(h, (k, w, y), x), (h, (k, x, w), y)])
        return ans
    out.update(canonical(s) for s in nni(t))
    return out


def all_trees(n, m):
    ans = set()
    def build(forest, ranks, i):
        if len(forest) == 1:
            ans.add(canonical(forest[0])); return
        for a, b in combinations(range(len(forest)), 2):
            rest = [t for j, t in enumerate(forest) if j not in (a, b)]
            build(rest + [(ranks[i], forest[a], forest[b])], ranks, i + 1)
    for ranks in combinations(range(1, m + 1), n - 1):
        build(list(range(n)), ranks, 0)
    return sorted(ans, key=repr)


def literal_distance(source, target, m):
    """The source's unit-step protocol, selecting moves through graph adjacency."""
    t = canonical(source)
    dest_by_time = {h: c for c, h in info(target)}
    cost = 0
    for k in range(1, m + 1):
        if k in dest_by_time:
            c = dest_by_time[k]
            def height(s):
                return min(h for d, h in info(s) if d & c == c)
            h = height(t)
            while h > k:
                candidates = [s for s in neighbours(t, m) if height(s) == h - 1]
                assert len(candidates) == 1
                t = candidates[0]; h -= 1; cost += 1
        else:
            times = {h for c, h in info(t)}
            if k in times:
                j = k + 1
                while j in times:
                    j += 1
                assert j <= m
                for h in range(j - 1, k - 1, -1):
                    t = canonical(map_times(t, lambda z: z + 1 if z == h else z))
                    cost += 1
    assert info(t) == info(target)
    return cost


def check_gap():
    tested = 0
    for length in range(1, 6):
        for times in combinations(range(1, 9), length):
            for r in range(1, 8):
                u = list(times); cost = 0
                for k in range(1, r):
                    if k in u:
                        h = k
                        while h in u:
                            h += 1
                        for j in range(h - 1, k - 1, -1):
                            u[u.index(j)] += 1; cost += 1
                wanted = [max(h, r + j) for j, h in enumerate(times)]
                assert u == wanted
                assert cost == sum(v - h for v, h in zip(wanted, times))
                tested += 1
    return tested


def check_graphs():
    cases = [(2, 5), (3, 5), (4, 5), (5, 4)]
    comparisons = 0; vertices = 0; edges = 0
    for n, m in cases:
        trees = all_trees(n, m)
        ids = {t: i for i, t in enumerate(trees)}
        adj = [[ids[s] for s in neighbours(t, m)] for t in trees]
        vertices += len(trees); edges += sum(map(len, adj)) // 2
        for i, s in enumerate(trees):
            ds = {i: 0}; queue = deque([i])
            while queue:
                v = queue.popleft()
                for w in adj[v]:
                    if w not in ds:
                        ds[w] = ds[v] + 1; queue.append(w)
            assert len(ds) == len(trees)
            for j in range(i, len(trees)):
                t = trees[j]
                d, moves = distance(s, t, witness=True, check=True)
                assert d == ds[j], (n, m, s, t, d, ds[j])
                total, out, states = replay(s, moves, expanded=True)
                assert total == d and info(out) == info(t)
                assert len(states) == d + 1
                assert len(moves) <= 2 * (n - 1) ** 2
                comparisons += 1
    return {"vertices": vertices, "edges": edges, "unordered_pairs_with_diagonal": comparisons}


def random_tree(n, m, rng):
    forest = list(range(n))
    for h in sorted(rng.sample(range(1, m + 1), n - 1)):
        a, b = sorted(rng.sample(range(len(forest)), 2), reverse=True)
        x, y = forest.pop(a), forest.pop(b)
        forest.append((h, x, y))
    return canonical(forest[0])


def check_random():
    rng = Random(20261129)
    cases = 0
    for n in range(2, 10):
        for _ in range(12):
            m = 3 * n
            s, t = random_tree(n, m, rng), random_tree(n, m, rng)
            d = distance(s, t, check=True)
            assert d == literal_distance(s, t, m)
            assert d == distance(t, s, check=True)
            cases += 1
    # Uniform dilation does not preserve these distances: topology events have
    # unit cost. These large examples test the actual arithmetic, not scaling.
    big = 10**100
    large = 0
    for n in (2, 3, 5, 12, 30, 100):
        s, t = random_tree(n, 3 * n, rng), random_tree(n, 3 * n, rng)
        s = map_times(s, lambda h: big * h + h % 3)
        t = map_times(t, lambda h: big * h + h % 5)
        d, moves = distance(s, t, witness=True, check=True)
        total, out, _ = replay(s, moves)
        assert d == total and info(out) == info(t)
        assert d == distance(t, s, check=True)
        assert len(moves) <= 2 * (n - 1) ** 2
        large += 1
    return {"literal_protocol_pairs": cases, "hundred_digit_height_pairs": large}


def check_invalid():
    bad = [(1, 0, 0), (0, 0, 1), (2, (2, 0, 1), 2), (4, (1, 0, 1), (1, 2, 3))]
    for t in bad:
        try:
            MutableTree(t)
        except ValueError:
            pass
        else:
            raise AssertionError("Invalid input was accepted")
    return len(bad)


if __name__ == "__main__":
    import json
    report = {"gap_profiles": check_gap(), "graphs": check_graphs(),
              "random": check_random(), "invalid_inputs": check_invalid()}
    print(json.dumps(report, indent=2))
