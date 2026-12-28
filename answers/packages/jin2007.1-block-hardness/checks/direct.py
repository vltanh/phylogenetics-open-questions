"""Explicit certificates and independent search by subdivision and contraction."""

from itertools import combinations_with_replacement, permutations

from one_transfer import indexed_tree


def expand(arcs, route, k, spacers=False):
    """Form vertical arcs and transfer arcs for a route of distinct endpoints."""
    events = dict(route)
    assert len(events) == len(route) and set(events) <= set(arcs)
    assert sorted(x for _, seq in route for x in seq) == list(range(2*k))
    vertical = set()
    for u, v in arcs:
        start = u
        for p in events.get((u, v), ()):
            if spacers and p % 2:
                neutral = ("spacer", p)
                vertical.add((start, neutral))
                start = neutral
            end = ("event", p)
            vertical.add((start, end))
            start = end
        vertical.add((start, v))
    transfers = tuple((("event", 2*j), ("event", 2*j+1)) for j in range(k))
    return vertical, transfers


def consistent(strict, equal):
    """Contract equality classes and topologically eliminate strict arcs."""
    names = {v for pair in (*strict, *equal) for v in pair}
    parent = {v: v for v in names}

    def find(v):
        while parent[v] != v:
            v = parent[v]
        return v

    for u, v in equal:
        parent[find(v)] = find(u)
    adjacency = {find(x): [] for x in names}
    degree = dict.fromkeys(adjacency, 0)
    for u, v in strict:
        adjacency[find(u)].append(find(v))
        degree[find(v)] += 1
    active = [v for v in degree if not degree[v]]
    while active:
        for v in adjacency[active.pop()]:
            degree[v] -= 1
            if not degree[v]:
                active.append(v)
    return not any(degree.values())


def coexist(vertical, transfers):
    """Apply the path test of Moret et al., Definitions 3 and 4."""
    receivers = {r for _, r in transfers}
    edges, partners = {}, {}
    parent = {v: u for u, v in vertical}
    for u, v in vertical | transfers:
        edges.setdefault(u, set()).add(v)
    for donor, r in transfers:
        other = parent[r]
        partners.setdefault(donor, set()).add(other)
        partners.setdefault(other, set()).add(donor)
    for first in partners:
        active, seen = [(first, False)], set()
        while active:
            u, positive = active.pop()
            if (u, positive) in seen:
                continue
            seen.add((u, positive))
            if positive:
                if u in partners[first]:
                    return False
                active.extend((w, False) for w in partners.get(u, ()))
            active.extend((v, positive or v not in receivers) for v in edges.get(u, ()))
    return True


def valid(vertical, transfers, clocks):
    if clocks not in ("both", "stacked", "vertical", "coparent", "paths"):
        raise ValueError("Unknown timing model.")
    transfers = set(transfers)
    if (vertical & transfers or not consistent(vertical | transfers, set())):
        return False
    if clocks in ("both", "stacked", "vertical") and not consistent(vertical, transfers):
        return False
    if clocks in ("both", "stacked", "coparent", "paths"):
        receivers = {r for _, r in transfers}
        entering = {(u, v) for u, v in vertical if v in receivers}
        if clocks != "stacked" and any(u in receivers for u, _ in entering):
            return False
        if clocks == "paths":
            return coexist(vertical, transfers)
        if not consistent(vertical-entering, entering | transfers):
            return False
    return True


def choose(vertical, transfers, active):
    chosen = {transfers[j] for j in range(len(transfers)) if active >> j & 1}
    lost = {r for _, r in chosen}
    return chosen | {(u, v) for u, v in vertical if v not in lost}


def column_cost(root, arcs, column, marked=frozenset()):
    """Binary tree parsimony using free changes on specified arc cuts."""
    neighbors = {}
    for u, v in arcs:
        neighbors.setdefault(u, []).append(v)

    def visit(u):
        if isinstance(u, int):
            return ((0, 1) if column[u] == 0 else (1, 0))
        left = right = 0
        for v in neighbors.get(u, ()):
            a, b = visit(v)
            step = int((u, v) not in marked)
            left += min(a, b + step)
            right += min(a + step, b)
        return left, right

    return min(visit(root))


def best(root, vertical, transfers, columns, blocks):
    displays = [choose(vertical, transfers, active) for active in range(1 << len(transfers))]
    return sum(min(sum(column_cost(root, show, columns[j]) for j in block)
                   for show in displays) for block in blocks)


def replay(tree, columns, blocks, budget, clocks, result):
    expected, route, selected = result
    arcs, root, _ = indexed_tree(tree)
    k = len(selected)
    assert k <= budget
    vertical, transfers = expand(arcs, route, k)
    assert valid(vertical, transfers, clocks)
    for block in blocks:
        assert all(len({(mask >> i) & 1 for i in block}) <= 1 for mask in selected)
    bill = 0
    for i, column in enumerate(columns):
        active = sum(((mask >> i) & 1) << j for j, mask in enumerate(selected))
        bill += column_cost(root, choose(vertical, transfers, active), column)
    assert bill == expected == best(root, vertical, transfers, columns, blocks)
    if clocks == "vertical":
        padded, events = expand(arcs, route, k, spacers=True)
        assert valid(padded, events, "both")
        assert best(root, padded, events, columns, blocks) == expected


def enumerate_routes(arcs, k):
    """All placements up to naming the events in first appearance order."""
    for indices in combinations_with_replacement(range(len(arcs)), 2*k):
        for seq in permutations(range(2*k)):
            if list(dict.fromkeys(x//2 for x in seq)) != list(range(k)):
                continue
            route = {}
            for j, x in zip(indices, seq):
                route.setdefault(arcs[j], []).append(x)
            yield tuple(route.items())


def exhaustive(tree, columns, blocks, budget, clocks="both"):
    """Exact small-budget enumeration with repeated placements allowed."""
    arcs, root, _ = indexed_tree(tree)
    minimum = float("inf")
    for k in range(budget+1):
        for route in enumerate_routes(arcs, k):
            vertical, transfers = expand(arcs, route, k)
            if valid(vertical, transfers, clocks):
                minimum = min(minimum, best(root, vertical, transfers, columns, blocks))
    return minimum
