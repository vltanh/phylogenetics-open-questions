"""Finite, synthetic audits for the score interval and exact search."""
from itertools import combinations
from random import Random

from search import (compatible, edges, from_edges, interval_heuristic, neighbors,
                    score, solve, split_key)


def binary_trees(n):
    previous = [from_edges([(0, n), (1, n), (2, n)])]
    for leaf in range(3, n):
        node = n + leaf - 2
        current = []
        for old in previous:
            pairs = edges(old)
            for u, v in pairs:
                remaining = [pair for pair in pairs if pair != (u, v)]
                current.append(from_edges(remaining + [(u, node), (v, node), (leaf, node)]))
        previous = current
    return {split_key(tree, n): tree for tree in previous}


def contracted(tree, n, kept):
    forest = {u: u for u in tree}
    for index, (u, v) in enumerate((u, v) for u, v in edges(tree) if u >= n and v >= n):
        if index not in kept:
            before, after = forest[v], forest[u]
            for vertex in forest:
                if forest[vertex] == before:
                    forest[vertex] = after
    return from_edges((forest[u], forest[v]) for u, v in edges(tree) if forest[u] != forest[v])


def caterpillar(order):
    n = len(order)
    return from_edges(
        [(n + i, n + i + 1) for i in range(n - 3)]
        + [(taxon, n + min(max(position - 1, 0), n - 3))
           for position, taxon in enumerate(order)]
    )


def verify_gap():
    target = from_edges([(i, 4) for i in range(4)])
    assert score(target, 4, 0b0011, vertex_cut=True) == 1
    assert score(target, 4, 0b0011) == 2
    assert score(caterpillar([0, 1, 2, 3]), 4, 0b0011) == 1
    for m in range(2, 31):
        n = 2 * m + 3
        a, z, b = 0, 1, n - 1
        left, right = range(2, m + 2), range(m + 2, n - 1)
        source = caterpillar([a, z, *left, *right, b])
        interleaved = [leaf for pair in zip(left, right) for leaf in pair]
        target = caterpillar([a, *interleaved, z, b])
        target_splits = split_key(target, n)
        source_splits = split_key(source, n)
        assert set(source_splits).isdisjoint(target_splits)
        assert all(any(not compatible(a_side, b_side, n) for b_side in target_splits)
                   for a_side in source_splits)
        assert sum(sum(v >= n for v in source[u]) == 1 for u in source if u >= n) == 2
        char = sum(1 << leaf for leaf in [a, z, *left])
        assert score(source, n, char) == 1
        assert score(target, n, char) >= m
        assert interval_heuristic(source, target, n)(source) >= m - 1
    print("Four-tip star and one-trail family checked for m = 2 through 30")


def literal_score(tree, n, mask):
    """Enumerate full colourings on the internal vertices."""
    internal = sorted(u for u in tree if u >= n)
    pairs = edges(tree)
    best = len(pairs)
    for value in range(1 << len(internal)):
        colors = {u: (mask >> u) & 1 for u in range(n)}
        colors.update((u, (value >> j) & 1) for j, u in enumerate(internal))
        best = min(best, sum(colors[u] != colors[v] for u, v in pairs))
    return best


def verify_small():
    n = 6
    states = binary_trees(n)
    assert len(states) == 105
    targets = {}
    for source in states.values():
        for count in range(n - 2):
            for keep in combinations(range(n - 3), count):
                target = contracted(source, n, keep)
                targets[split_key(target, n)] = target
    assert len(targets) == 236
    masks = range(1 << (n - 1))
    hard = {k: {m: literal_score(t, n, m) for m in masks} for k, t in states.items()}
    assert all(score(t, n, m) == hard[k][m]
               for k, t in states.items() for m in masks)
    for key, target in targets.items():
        compatible_keys = [state for state in states if set(key).issubset(state)]
        for mask in masks:
            lo = score(target, n, mask, vertex_cut=True)
            hi = score(target, n, mask)
            literal = {hard[state][mask] for state in compatible_keys}
            assert literal == set(range(lo, hi + 1))
    print(f"Exact intervals on {len(targets) * len(masks)} target/character pairs")

    transitions = {key: dict(neighbors(state, n)) for key, state in states.items()}
    for key, candidates in transitions.items():
        assert len(candidates) == 2 * (n - 3) * (2 * n - 7)
        for other in candidates:
            assert key in transitions[other]
            assert all(abs(hard[key][mask] - hard[other][mask]) <= 1 for mask in masks)
    print(f"Per-character consistency on {sum(map(len, transitions.values()))} directed SPR edges")

    rng = Random(18417)
    keys = list(states)
    target_keys = list(targets)
    examples = [(rng.choice(keys), rng.choice(target_keys)) for _ in range(100)]
    a_expanded = b_expanded = 0
    for source_key, target_key in examples:
        source, target = states[source_key], targets[target_key]
        h = interval_heuristic(source, target, n)
        for key, tree in states.items():
            assert (h(tree) == 0) == set(target_key).issubset(key)
        fetch = lambda key, tree: transitions[key].items()
        exact, path, a_visits = solve(source, target, n, expand_neighbors=fetch)
        bfs, _, b_visits = solve(source, target, n, use_bound=False, expand_neighbors=fetch)
        assert exact == bfs == len(path) - 1
        assert split_key(path[0], n) == source_key
        assert set(target_key).issubset(split_key(path[-1], n))
        for first, second in zip(path, path[1:]):
            assert split_key(second, n) in transitions[split_key(first, n)]
        a_expanded += a_visits
        b_expanded += b_visits
    print(f"100 exact pair searches agree, A* expanded {a_expanded}, breadth first {b_expanded}")


if __name__ == "__main__":
    verify_gap()
    verify_small()
