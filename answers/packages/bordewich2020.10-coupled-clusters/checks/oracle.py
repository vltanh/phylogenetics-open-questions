"""Binary DAG generation in topological order, with switching and host checks."""

from collections import Counter
from functools import cache
from itertools import combinations, product

from components import laminar, undominated


def networks(n, r):
    """Enumerate rooted binary DAGs with leaves 0 through n minus one."""
    if n == 1:
        if r == 0:
            yield (0, {0}, set())
        return
    internal = n - 1 + 2 * r
    order = list(range(n, n + internal)) + list(range(n))
    for retics in combinations(order[1:internal], r):
        capacity = {v: 1 if v in retics else 2 for v in order[:internal]}

        def generate(i, arcs, capacity=capacity, retics=retics):
            if i == len(order):
                assert sum(capacity.values()) == 0
                yield n, set(order), arcs
                return
            child = order[i]
            available = [v for v in order[:i] if capacity.get(v, 0)]
            for incoming in combinations(available, 2 if child in retics else 1):
                for v in incoming:
                    capacity[v] -= 1
                yield from generate(i + 1, arcs | {(v, child) for v in incoming})
                for v in incoming:
                    capacity[v] += 1

        yield from generate(1, set())


def validate(witness, taxa):
    """Check every degree, root reachability, acyclicity and the exact rank."""
    root, vertices, arcs = witness
    assert root in vertices and taxa <= vertices
    assert all(u != v and {u, v} <= vertices for u, v in arcs)
    children = {v: {w for u, w in arcs if u == v} for v in vertices}
    incoming = Counter(v for _, v in arcs)
    retics = set()
    for v in vertices:
        deg = (incoming[v], len(children[v]))
        if len(taxa) == 1:
            assert v == root and v in taxa and deg == (0, 0)
        elif v == root:
            assert v not in taxa and deg == (0, 2)
        elif v in taxa:
            assert deg == (1, 0)
        else:
            assert deg in {(1, 2), (2, 1)}
            if deg == (2, 1):
                retics.add(v)
    queue = [root]
    reached = set()
    while queue:
        v = queue.pop()
        assert v not in reached
        reached.add(v)
        for w in children[v]:
            incoming[w] -= 1
            if not incoming[w]:
                queue.append(w)
    assert reached == vertices
    assert len(arcs) + 1 - len(vertices) == len(retics)
    return retics


def switch_clusters(witness, taxa):
    root, vertices, arcs = witness
    retics = sorted(validate(witness, taxa))
    parents = {v: {u for u, w in arcs if w == v} for v in retics}
    result = set()
    for choice in product(*(parents[r] for r in retics)):
        active = arcs - {
            (u, r)
            for r, p in zip(retics, choice, strict=True)
            for u in parents[r] - {p}
        }

        @cache
        def leaves(v, active=frozenset(active)):
            if v in taxa:
                return frozenset({v})
            return frozenset().union(*(leaves(w) for u, w in active if u == v))

        assert leaves(root) == taxa
        labels = {v: leaves(v) for v in vertices}
        vertices_out = set(labels.values()) - {frozenset()}
        edges = {
            (labels[u], labels[v])
            for u, v in active
            if labels[v] and labels[u] != labels[v]
        }
        assert len(vertices_out) == 2 * len(taxa) - 1
        assert all(a > b for a, b in edges)
        indeg = Counter(v for _, v in edges)
        outdeg = Counter(u for u, _ in edges)
        assert all(
            indeg[c] == (c != taxa) and outdeg[c] == 2 * (len(c) > 1)
            for c in vertices_out
        )
        proper = frozenset(c for c in vertices_out if 1 < len(c) < len(taxa))
        assert len(proper) == max(0, len(taxa) - 2)
        assert all(laminar(a, b) for a, b in combinations(proper, 2))
        result.add(proper)
    assert len(result) <= 2 ** len(retics)
    return frozenset(result)


def answer(switch_sets, profile):
    return any(
        all(any(row <= s for s in choices) for row in profile)
        for choices in switch_sets
    )


def read_host(profile, switches):
    """Encode one mark per cluster, choosing between available switching trees."""
    rows = undominated(profile)
    labels = {c: (i, c) for i, row in enumerate(switches) for c in row}
    requested = frozenset().union(*rows)
    marks = {c: labels[c] for c in requested}
    coupled = {r for r in rows if len(r) >= 2}
    incidence = {(i, marks[c]) for i, t in enumerate(coupled) for c in t}
    decoded = {frozenset()}
    decoded.update(frozenset({v[1]}) for v in marks.values())
    decoded.update(
        frozenset(m[1] for j, m in incidence if i == j) for i in range(len(coupled))
    )
    assert undominated(decoded) == rows
    return decoded
