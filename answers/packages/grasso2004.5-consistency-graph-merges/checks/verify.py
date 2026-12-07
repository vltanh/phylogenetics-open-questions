"""Exact tests for library routing, graph scores, and acyclic graph fusion."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

IMPOSSIBLE = float("-inf")


def make_guide(leaves, index=()):
    if not leaves:
        raise ValueError('a guide requires at least one leaf')
    if len(leaves) == 1:
        yield leaves[0], index
    else:
        split = len(leaves) // 2
        yield from make_guide(leaves[:split], index + (0,))
        yield from make_guide(leaves[split:], index + (1,))


def common_prefix(left, right):
    stop = 0
    for a, b in zip(left, right):
        if a != b:
            break
        stop += 1
    return left[:stop]


def distribute(weights, leaf_paths, alpha):
    """Route one primary weight per unordered cross-sequence pair."""
    by_center = defaultdict(dict)
    output = defaultdict(Counter)
    def add(a, b, value):
        if a[0] != b[0]:
            slot = common_prefix(leaf_paths[a[0]], leaf_paths[b[0]])
            output[slot][tuple(sorted((a, b)))] += alpha[a[0]] * alpha[b[0]] * value
    for (a, b), value in weights.items():
        if a[0] == b[0] or not value >= 0 or b in by_center[a]:
            raise ValueError('expected a single nonnegative weight per cross-sequence pair')
        if value == 0:
            continue
        by_center[a][b] = value
        by_center[b][a] = value
        add(a, b, value)
    for tips in by_center.values():
        for a, b in combinations(tips, 2):
            add(a, b, min(tips[a], tips[b]))
    return output


def validate_dag(graph):
    if not graph or any(not 0 <= p < u for u, row in enumerate(graph) for p, _ in row):
        raise ValueError('expected a nonempty DAG with predecessors in topological order')


def graph_scores(left, right, match, change, split):
    validate_dag(left)
    validate_dag(right)
    # A cell stores scores for match, advance left, and advance right.
    moves = ((1, 1), (1, 0), (0, 1))
    m, n = len(left), len(right)
    scores = [[(IMPOSSIBLE,) * 3 for _ in right] for _ in left]
    scores[0][0] = (0, IMPOSSIBLE, IMPOSSIBLE)
    for u in range(m):
        first_scan = {}
        if split:
            for q, t in product(range(n), range(3)):
                first_scan[q, t] = max((scores[p][q][t] + w for p, w in left[u]),
                                       default=IMPOSSIBLE)
        for v in range(n):
            if u == v == 0:
                continue
            best = []
            for s, (advance_left, advance_right) in enumerate(moves):
                by_state = []
                for t in range(3):
                    if split and advance_left:
                        value = (max((first_scan[q, t] + w for q, w in right[v]),
                                     default=IMPOSSIBLE) if advance_right else first_scan[v, t])
                    else:
                        left_edges = left[u] if advance_left else ((u, 0),)
                        right_edges = right[v] if advance_right else ((v, 0),)
                        value = max((scores[p][q][t] + w + z
                                     for (p, w), (q, z) in product(left_edges, right_edges)),
                                    default=IMPOSSIBLE)
                    by_state.append(value + change[u, v, t, s])
                best.append(max(by_state) + (match[u, v] if s == 0 else 0))
            scores[u][v] = tuple(best)
    return scores


def random_dag(n, rng):
    return tuple(tuple((p, rng.randrange(-3, 5)) for p in range(u)
                       if p == u - 1 or rng.randrange(3) == 0) for u in range(n))


def path(graph, rng):
    u = len(graph) - 1
    vertices = [u]
    while u:
        u, _ = rng.choice(graph[u])
        vertices.append(u)
    return vertices[::-1]


def quotient_is_acyclic(left, right, matched):
    validate_dag(left)
    validate_dag(right)
    matched = tuple(matched)
    image_right = dict((v, u) for u, v in matched)
    if len(image_right) != len(matched) or len({u for u, _ in matched}) != len(matched) or any(
        not 0 <= u < len(left) or not 0 <= v < len(right) for u, v in matched
    ):
        raise ValueError('matched vertices must form a partial bijection between the graphs')
    shared = len(left)
    arcs = set((p, u) for u, row in enumerate(left) for p, _ in row)
    for v, row in enumerate(right):
        arcs.update((image_right.get(q, shared + q), image_right.get(v, shared + v))
                    for q, _ in row)
    nodes = {node for arc in arcs for node in arc}
    while nodes:
        available = nodes - {v for _, v in arcs}
        if not available:
            return False
        nodes -= available
        arcs = {(u, v) for u, v in arcs if u not in available}
    return True


def run():
    rng = Random(3550)
    line = ((), ((0, 0),))
    assert not quotient_is_acyclic(line, line, ((0, 1), (1, 0)))
    try:
        quotient_is_acyclic(line, line, ((0, 0), (0, 1)))
    except ValueError:
        pass
    else:
        raise AssertionError('a repeated source vertex was accepted')
    buckets_checked = cells = quotient = 0
    for _ in range(120):
        leaf_count = rng.randrange(2, 9)
        residues = [(a, i) for a in range(leaf_count) for i in range(rng.randrange(2, 6))]
        alpha = {i: rng.randrange(1, 9) for i in range(leaf_count)}
        guide = dict(make_guide(list(range(leaf_count))))
        weights = {(a, b): rng.randrange(1, 11) for a, b in combinations(residues, 2)
                   if a[0] != b[0] and rng.randrange(4) == 0}
        got = distribute(weights, guide, alpha)
        def primary(a, b):
            return weights.get(tuple(sorted((a, b))), 0)
        for a, b in combinations(residues, 2):
            if a[0] == b[0]:
                continue
            merge = common_prefix(guide[a[0]], guide[b[0]])
            expected = primary(a, b) + sum(min(primary(a, z), primary(b, z)) for z in residues)
            assert got[merge][a, b] == alpha[a[0]] * alpha[b[0]] * expected
            buckets_checked += 1
    for _ in range(480):
        m, n = (rng.randrange(1, 12) for _ in range(2))
        left, right = random_dag(m, rng), random_dag(n, rng)
        match = {(u, v): rng.randrange(-8, 12) for u, v in product(range(m), range(n))}
        change = {(u, v, t, s): rng.choice((*range(-4, 2), IMPOSSIBLE))
                  for u, v, t, s in product(range(m), range(n), range(3), range(3))}
        assert graph_scores(left, right, match, change, False) == graph_scores(
            left, right, match, change, True
        )
        cells += m * n
        p, q = path(left, rng), path(right, rng)
        count = rng.randrange(1 + min(len(p), len(q)))
        assert quotient_is_acyclic(left, right, list(zip(sorted(rng.sample(p, count)),
                                                        sorted(rng.sample(q, count)))))
        quotient += 1
    print(f"{buckets_checked} routed residue pairs; {cells} graph-DP cells; {quotient} fused path pairs")


if __name__ == "__main__":
    run()
