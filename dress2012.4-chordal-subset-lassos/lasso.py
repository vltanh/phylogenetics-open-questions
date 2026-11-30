"""Exact fixed-tree lasso recognition for chordal cord graphs.

All trees are unrooted binary trees with leaf labels 0,...,n-1.
The algorithm is combinatorial; completion assumes exact tree distances.
"""
from itertools import combinations


def pair(a, b):
    return (a, b) if a < b else (b, a)


def validate_tree(n, tree_edges):
    if not isinstance(n, int) or n < 3:
        raise ValueError("at least three taxa are required")
    adj = {}
    seen = set()
    for a, b in tree_edges:
        if not isinstance(a, int) or not isinstance(b, int) or a < 0 or b < 0:
            raise ValueError("tree vertices must be nonnegative integers")
        if a == b or pair(a, b) in seen:
            raise ValueError("tree edges must be distinct nonloops")
        seen.add(pair(a, b))
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    if any(x not in adj or len(adj[x]) != 1 for x in range(n)):
        raise ValueError("0,...,n-1 must be exactly the leaves")
    if any(len(vs) != 3 for v, vs in adj.items() if v >= n):
        raise ValueError("every interior vertex must have degree three")
    reached, todo = set(), [0]
    while todo:
        v = todo.pop()
        if v not in reached:
            reached.add(v)
            todo.extend(adj[v] - reached)
    if reached != set(adj) or len(seen) != len(adj) - 1:
        raise ValueError("edges must form a connected acyclic graph")
    return adj


def cord_graph(n, cords):
    graph = [set() for _ in range(n)]
    for a, b in cords:
        if not isinstance(a, int) or not isinstance(b, int) or not (0 <= a < n and 0 <= b < n):
            raise ValueError("cord endpoints must be taxa")
        if a == b:
            raise ValueError("cords must join distinct taxa")
        graph[a].add(b)
        graph[b].add(a)
    return graph


def cords_from_subsets(n, subsets):
    cords = set()
    for subset in subsets:
        values = set(subset)
        if any(not isinstance(x, int) or not 0 <= x < n for x in values):
            raise ValueError("subset members must be taxa")
        cords.update(combinations(sorted(values), 2))
    return cords


def perfect_elimination_order(graph):
    """Maximum cardinality search, followed by an independent PEO check.

    The dense implementation takes O(n^2+m) time.  The check uses the first
    later neighbor as parent, not a cubic enumeration of neighbor pairs.
    """
    n = len(graph)
    remaining = set(range(n))
    weights = [0] * n
    search = []
    while remaining:
        v = max(remaining, key=lambda w: (weights[w], -w))
        remaining.remove(v)
        search.append(v)
        for w in graph[v] & remaining:
            weights[w] += 1
    order = search[::-1]
    rank = {v: i for i, v in enumerate(order)}
    for v in order:
        later = [w for w in graph[v] if rank[w] > rank[v]]
        if later:
            parent = min(later, key=rank.__getitem__)
            if any(w != parent and w not in graph[parent] for w in later):
                return None
    return order


def branch_leaves(adj, start, blocked, active):
    result, todo = set(), [(start, blocked)]
    while todo:
        v, previous = todo.pop()
        if v in active:
            result.add(v)
        todo.extend((w, v) for w in adj[v] if w != previous)
    return result


def recognize(n, tree_edges, cords):
    """Return a tight shelling certificate, or None for a chordal non-lasso.

    Nonchordal graphs raise ValueError: their lasso status is outside this
    algorithm's domain. Recognition and extraction take O(n^2+L) time for
    L input cord records, and O(n^2) space. The certificate includes the
    quadratic shelling; for a cord set, L is its number of distinct edges.
    """
    adj = validate_tree(n, tree_edges)
    graph = cord_graph(n, cords)
    order = perfect_elimination_order(graph)
    if order is None:
        raise ValueError("cord graph is not chordal; lasso status is undecided")
    active = set(range(n))
    steps, supports = [], []
    selected = set()
    for x in order[:-3]:
        v, = adj[x]
        a, b = sorted(adj[v] - {x})
        left = branch_leaves(adj, a, v, active)
        right = branch_leaves(adj, b, v, active)
        ys, zs = left & graph[x], right & graph[x]
        if not ys or not zs:
            return None
        y, z = min(ys), min(zs)
        # This is also checked explicitly rather than merely trusting MCS.
        assert z in graph[y]
        selected.update((pair(x, y), pair(x, z)))
        # A bounded-label scan costs O(n) per deletion, with no sorting factor.
        steps.append({"x": x, "y": y, "z": z,
                      "side_y": [w for w in range(n) if w in left],
                      "side_z": [w for w in range(n) if w in right]})
        supports.append({"interior": v, "triple": [x, y, z]})
        active.remove(x)
        adj[a].remove(v); adj[b].remove(v)
        adj[a].add(b); adj[b].add(a)
        del adj[x]; del adj[v]
    base = sorted(active)
    if any(b not in graph[a] for a, b in combinations(base, 2)):
        return None
    selected.update(combinations(base, 2))
    interior, = (v for v in adj if v not in active)
    supports.append({"interior": interior, "triple": base})
    shelling = []
    for step in reversed(steps):
        x, y, z = step["x"], step["y"], step["z"]
        for w in step["side_y"]:
            if w != y:
                # Displayed quartet: xz | yw.
                shelling.append({"pair": list(pair(x, w)),
                                 "quartet": [[x, z], [y, w]],
                                 "plus": [list(pair(x, y)), list(pair(z, w))],
                                 "minus": list(pair(y, z))})
        for w in step["side_z"]:
            if w != z:
                # Displayed quartet: xy | zw.
                shelling.append({"pair": list(pair(x, w)),
                                 "quartet": [[x, y], [z, w]],
                                 "plus": [list(pair(x, z)), list(pair(y, w))],
                                 "minus": list(pair(y, z))})
    assert len(selected) == 2 * n - 3
    assert len(shelling) + len(selected) == n * (n - 1) // 2
    return {"n": n, "peo": order, "base": base, "steps": steps,
            "selected": [list(p) for p in sorted(selected)],
            "supports": supports, "shelling": shelling}


def solve(n, tree_edges, subsets):
    return recognize(n, tree_edges, cords_from_subsets(n, subsets))


def complete(certificate, observed):
    """Complete exact distances from the selected 2n-3 pairs.

    Values may be integers, fractions, or exact symbolic scalars.  This is not
    a noisy-data fitting algorithm.  No unobserved distance is read.
    """
    distance = {tuple(p): observed[tuple(p)] for p in certificate["selected"]}
    for row in certificate["shelling"]:
        a, b = (tuple(p) for p in row["plus"])
        c, target = tuple(row["minus"]), tuple(row["pair"])
        if target in distance:
            raise ValueError("duplicate target in shelling certificate")
        distance[target] = distance[a] + distance[b] - distance[c]
    return distance
