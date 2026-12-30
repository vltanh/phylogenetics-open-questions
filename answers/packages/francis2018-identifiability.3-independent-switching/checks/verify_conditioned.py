"""Exact conditional-row tests from pruning and integer paths."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product

from networks import assignment_data, expand, networks, pair, unpack


def partition(keys, axes):
    rows = defaultdict(list)
    for bits in keys:
        rows[tuple(bits[i] for i in axes)].append(bits)
    return list(rows.values())


def score(keys, values):
    return {i: sum(values[b][i] for b in keys)/len(keys) for i in values[keys[0]]}


def prune(graph, order, z, k, size):
    """Direct conditional expectations of products of centered letter tests."""
    parents, _, leaves, root, depth = unpack(graph)
    weights = [[z*(x == y) + (1-z)/k for y in range(k)] for x in range(k)]
    rows = {}
    for bits in product(range(2), repeat=len(order)):
        up = {v: next(iter(parents[v])) for v in depth if v != root}
        for v, bit in zip(order, bits, strict=True):
            up[v] = sorted(parents[v], key=lambda j: (depth[j], j), reverse=True)[bit]
        row = {}
        for subset in combinations(sorted(leaves), size):
            table = {v: [k*(letter == 0) - 1 if v in subset else 1 for letter in range(k)]
                     for v in depth}
            for v in sorted(depth, key=depth.get, reverse=True):
                if v != root:
                    for c in range(k):
                        table[up[v]][c] *= sum(weights[c][t]*table[v][t] for t in range(k))
            row[subset] = sum(table[root])/k
        rows[bits] = row
    return rows


def tripods(axes, leaves, distances, f, t):
    """The earlier bits fix the parental path. Later choices cannot change this triple."""
    for i in axes:
        for keys in partition(distances, range(i)):
            near = next(b for b in keys if not b[i])
            far = next(b for b in keys if b[i])
            for x, y, w in permutations(leaves, 3):
                a, b, c = pair(x, y), pair(y, w), pair(x, w)
                delta = distances[far][a] - distances[near][a]
                if delta <= 0:
                    continue
                if all((distances[u][a], distances[u][b], distances[u][c]) ==
                       (distances[near][a] + u[i]*delta, distances[near][b] - u[i]*delta,
                        distances[near][c]) for u in keys):
                    break
            else:
                raise AssertionError("missing opposite paths")
    for u in distances:
        for triple in t[u]:
            x, y, w = triple
            assert t[u][triple]**2 == f[u][x, y]*f[u][y, w]*f[u][x, w]


def triple_gap(keys, f, t):
    fv, tv = score(keys, f), score(keys, t)
    return any(tv[x, y, w]**2 < fv[x, y]*fv[y, w]*fv[x, w] for x, y, w in tv)


def local_witness(groups, fresh, distances):
    """Search for a short swing and a local peel without using graph classes."""
    swing, peel = False, False
    for keys in groups:
        paths = [tuple(distances[u][p] for u in keys) for p in distances[keys[0]]]
        for x in paths:
            for i in fresh:
                for d in (1, 2):
                    if all(n == min(x) + d*u[i] for n, u in zip(x, keys, strict=True)):
                        swing = True
            peel |= max(x) == 2
            for y in paths:
                diff = {a-b for a, b in zip(x, y, strict=True)}
                peel |= diff in ({1}, {0, 1})
                if max(x) == min(x) and diff == {-1, 1}:
                    peel |= any(all(b == x[0]-1 + 2*(u[i] == o)
                                    for u, b in zip(keys, y, strict=True))
                                for i in fresh for o in range(2))
    return swing and peel


def delta(f, x, y, z, w):
    return f[pair(x, y)]*f[pair(z, w)] - f[pair(y, z)]*f[pair(x, w)]


def quartet_value(f, x, y, z, w):
    return f[pair(x, z)]*f[pair(y, w)] + abs(delta(f, x, y, z, w))


def crossing(keys, leaves, fresh, switch, f, q):
    """Average earlier local choices and search all quartet orientations."""
    later = [i for i in fresh if i > switch]
    cells = partition(keys, [switch, *later])
    cell = {tuple(key[0][i] for i in [switch, *later]): score(key, f) for key in cells}
    for group in cells:
        fv, qv = score(group, f), score(group, q)
        for subset, value in qv.items():
            assert value == quartet_value(fv, *subset)
    fv, qv = score(keys, f), score(keys, q)
    for x, y, z, w in permutations(leaves, 4):
        if quartet_value(fv, x, y, z, w) >= qv[tuple(sorted((x, y, z, w)))]:
            continue
        a, b, c = pair(x, y), pair(y, z), pair(x, z)
        i, j = pair(x, w), pair(z, w)
        if len({v[c] for v in cell.values()}) != 1:
            continue
        if any(len({(v[a], v[b]) for u, v in cell.items() if u[0] == bit}) > 1
               for bit in range(2)):
            continue
        shared = False
        for suffix in product(range(2), repeat=len(later)):
            left, right = cell[(0, *suffix)], cell[(1, *suffix)]
            if (left[i], left[j]) == (right[i], right[j]):
                continue
            if left[i]/left[a] == left[j]/left[b] == right[i]/right[a] == right[j]/right[b]:
                shared = True
            else:
                break
        else:
            det = [delta(v, x, y, z, w) for v in cell.values()]
            assert min(det) < 0 < max(det)
            assert delta(fv, x, y, z, w) == sum(det)/len(det)
            return "shared ascent" if shared else "independent ascent"
    return None


def check_network(graph, z, k):
    parents, children, leaves, root, _ = unpack(graph)
    order, _, distances = assignment_data(graph)
    axes = range(len(order))
    local = set()
    for i, v in enumerate(order):
        u, w = parents[v]
        if u in parents[w] or w in parents[u] or parents[v] == children[root]:
            local.add(i)
    f = {u: {p: z**d for p, d in row.items()} for u, row in distances.items()}
    t = {}
    for u, d in distances.items():
        t[u] = {}
        for triple in combinations(sorted(leaves), 3):
            total = sum(d[p] for p in combinations(triple, 2))
            assert total % 2 == 0
            t[u][triple] = z**(total//2)
    centered = prune(graph, order, z, k, 3)
    for u in centered:
        for p in centered[u]:
            assert centered[u][p] == (k-1)*(k-2)*t[u][p]
    assert prune(graph, order, z, 2, 2) == f
    tripods(axes, leaves, distances, f, t)
    q = prune(graph, order, z, 2, 4)
    for u in q:
        for subset in q[u]:
            assert q[u][subset] == quartet_value(f[u], *subset)
    witnesses = set()
    for mask in product(range(2), repeat=len(order)):
        fresh = [i for i in axes if mask[i]]
        groups = partition(distances, [i for i in axes if not mask[i]])
        if not fresh:
            continue
        assert all(triple_gap(keys, f, t) for keys in groups)
        nonlocal_bits = [i for i in fresh if i not in local]
        if not nonlocal_bits:
            assert local_witness(groups, fresh, distances), (graph, mask)
            witnesses.add("local")
            continue
        switch = min(nonlocal_bits)
        choices = [crossing(keys, leaves, fresh, switch, f, q) for keys in groups]
        assert any(choices), (graph, mask)
        witnesses.update(item for item in choices if item)
        if not all(choices):
            witnesses.add("persistent selection")
        if switch > min(fresh):
            witnesses.add("earlier collapse")
    return witnesses


def main():
    branches = set()
    for n in range(2, 5):
        for graph in networks(n):
            branches.update(check_network(graph, Q(3, 5), 3))
    # A root diamond, a triangle below it and reticulations spanning branches.
    graph = frozenset()
    for a, b, hybrid in [(0, 1, False), (1, 2, False), (0, 2, True),
                         (2, 3, False), (2, 3, True), (2, 4, False),
                         (0, 4, True), (3, 5, False), (4, 5, True)]:
        graph = expand(graph, a, b, hybrid)
    for z in [Q(1, 100), Q(7, 8), Q(99, 100)]:
        branches.update(check_network(graph, z, 4))
    assert {"shared ascent", "independent ascent", "persistent selection",
            "earlier collapse", "local"} <= branches
    print("PASS conditional emissions, opposite paths, binary peel and quartet tests", sorted(branches))


if __name__ == "__main__":
    main()
