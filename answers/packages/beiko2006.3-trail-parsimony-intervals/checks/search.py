"""Topology-only unrooted SPR on trees with leaves 0, ..., n - 1."""
from heapq import heappop, heappush
from itertools import count


def edges(tree):
    return [(u, v) for u in sorted(tree) for v in sorted(tree[u]) if u < v]


def from_edges(pairs):
    tree = {}
    for u, v in pairs:
        tree.setdefault(u, set()).add(v)
        tree.setdefault(v, set()).add(u)
    return tree


def traversal(tree):
    order = [next(iter(tree))]
    parent = {order[0]: None}
    for u in order:
        for v in tree[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)
    return order, parent


def split_key(tree, n):
    order, parent = traversal(tree)
    full = (1 << n) - 1
    below = {u: 1 << u if u < n else 0 for u in order}
    internal = []
    for u in reversed(order[1:]):
        p = parent[u]
        side = below[u]
        below[p] |= side
        if u >= n and p >= n:
            internal.append(min(side, full ^ side))
    return tuple(sorted(internal))


def compatible(a, b, n):
    full = (1 << n) - 1
    return not (a & b and a & (full ^ b) and (full ^ a) & b
                and (full ^ a) & (full ^ b))


def score(tree, n, mask, vertex_cut=False):
    """Hard binary parsimony, or a minimum separating vertex set size."""
    order, parent = traversal(tree)
    states = (0, 1, 2) if vertex_cut else (0, 1)
    impossible = 2 * len(tree) + 1
    costs = {}
    for u in reversed(order):
        observed = (mask >> u) & 1 if u < n else None
        values = []
        for state in states:
            if observed is not None and state not in (observed, 2):
                values.append(impossible)
                continue
            total = int(state == 2)
            for child in tree[u] - {parent[u]}:
                candidates = []
                for nxt in states:
                    opposite = state != nxt and state != 2 and nxt != 2
                    penalty = impossible if vertex_cut and opposite else int(opposite)
                    candidates.append(costs[child][nxt] + penalty)
                total += min(candidates)
            values.append(total)
        costs[u] = values
    return min(costs[order[0]])


def character_pool(source, target, n):
    target_splits = set(split_key(target, n))
    trail_splits = {a for a in split_key(source, n)
                    if any(not compatible(a, b, n) for b in target_splits)}
    return sorted(trail_splits | target_splits)


def interval_heuristic(source, target, n):
    intervals = [(m, score(target, n, m, vertex_cut=True), score(target, n, m))
                 for m in character_pool(source, target, n)]

    def heuristic(tree):
        bound = 0
        for mask, lower, upper in intervals:
            value = score(tree, n, mask)
            bound = max(bound, lower - value, value - upper)
        return bound

    return heuristic


def disconnect(tree, u, v):
    tree[u].remove(v)
    tree[v].remove(u)


def connect(tree, u, v):
    tree[u].add(v)
    tree[v].add(u)


def neighbors(tree, n):
    """Every distinct nonidentity binary unrooted SPR neighbor."""
    seen = {split_key(tree, n)}
    for a, b in edges(tree):
        for kept, detached in ((a, b), (b, a)):
            if kept < n:
                continue
            forest = {u: set(vs) for u, vs in tree.items()}
            disconnect(forest, kept, detached)
            left, right = sorted(forest[kept])
            disconnect(forest, kept, left)
            disconnect(forest, kept, right)
            connect(forest, left, right)
            remainder = [left]
            visited = {left}
            for u in remainder:
                for v in sorted(forest[u] - visited):
                    visited.add(v)
                    remainder.append(v)
            for u in sorted(remainder):
                for v in sorted(forest[u]):
                    if u >= v or {u, v} == {left, right}:
                        continue
                    moved = {x: set(vs) for x, vs in forest.items()}
                    disconnect(moved, u, v)
                    connect(moved, kept, u)
                    connect(moved, kept, v)
                    connect(moved, kept, detached)
                    key = split_key(moved, n)
                    if key not in seen:
                        seen.add(key)
                        yield key, moved


def solve(source, target, n, use_bound=True, expand_neighbors=None):
    """Return shortest length, one explicit shortest path, and expansions."""
    target_splits = set(split_key(target, n))
    start = split_key(source, n)
    heuristic = interval_heuristic(source, target, n) if use_bound else lambda _: 0
    if expand_neighbors is None:
        expand_neighbors = lambda key, tree: neighbors(tree, n)
    estimate = heuristic(source)
    serial = count()
    pending = [(estimate, estimate, next(serial), 0, start)]
    best = {start: 0}
    predecessor = {}
    trees = {start: source}
    expansions = 0
    while pending:
        _, _, _, g, key = heappop(pending)
        if best[key] != g:
            continue
        if target_splits.issubset(key):
            path = [trees[key]]
            while key in predecessor:
                key = predecessor[key]
                path.append(trees[key])
            return g, list(reversed(path)), expansions
        expansions += 1
        for other, candidate in expand_neighbors(key, trees[key]):
            new_cost = g + 1
            if new_cost < best.get(other, float("inf")):
                best[other] = new_cost
                predecessor[other] = key
                trees[other] = candidate
                bound = heuristic(candidate)
                heappush(pending, (new_cost + bound, bound, next(serial), new_cost, other))
    raise ValueError("No binary refinement of the target was reached")
