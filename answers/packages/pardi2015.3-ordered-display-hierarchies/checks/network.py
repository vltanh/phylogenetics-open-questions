"""Independent exact tests on weighted DAGs, including invisible attachment choices."""

from fractions import Fraction as Q

from chains import evaluate, laws, recover, states


ROOT = '*'


def observed(parents, leaves):
    """Return root distances and shared root lengths of the realized tree."""
    paths = {}
    for x in leaves:
        v, path = x, []
        while v != ROOT:
            upper, length = parents[v]
            path.append((upper, v, length))
            v = upper
        paths[x] = tuple(reversed(path))
    keys = {x: (x, distance(p)) for x, p in paths.items()}
    co = tuple(sorted((keys[x], keys[y], common(paths[x], paths[y]))
                      for x in leaves for y in leaves))
    return co, {keys[x]: p for x, p in paths.items()}


def distance(p):
    return sum(e[2] for e in p)


def common(p, q):
    total = 0
    for a, b in zip(p, q):
        if a != b:
            break
        total += a[2]
    return total


def occurrences(p):
    return [(p[:i], distance(p[:i])) for i in range(1, len(p) + 1)]


def merge(parent, a, b):
    a, b = find(parent, a), find(parent, b)
    if a != b:
        parent[b] = a


def find(parent, a):
    while parent[a] != a:
        a = parent[a]
    return a


def fold(observations, truth):
    """Recover unrolled prefixes, then identify original vertices by primitive meetings."""
    co = {}
    for obs in observations:
        for i, j, depth in obs:
            assert co.setdefault((i, j), depth) == depth
    keys = sorted(i for i, j in co if i == j)
    wide = {(i, j): co.get((i, j), 0) for i in keys for j in keys}
    for k in keys:
        for i in keys:
            for j in keys:
                wide[i, j] = max(wide[i, j], min(wide[i, k], wide[k, j]))
    assert all(wide[i, j] == common(truth[i], truth[j]) for i in keys for j in keys)

    def node(i, d):
        return d, frozenset(j for j in keys if wide[i, j] >= d)

    walks, height = {}, {}
    for i in keys:
        cuts = sorted({wide[i, j] for j in keys if wide[i, j] > 0})
        walks[i] = [node(i, d) for d in cuts]
        for d, block in walks[i]:
            height[d, block] = max(j[1] - d for j in block)

    def blocked(a, b):
        return height[a] == height[b] and not any(
            (i, j) in co for i in a[1] for j in b[1])

    def precedes(a, b):
        return a[0] <= b[0] and a[1] >= b[1]

    pairs = [(a, b) for a in height for b in height if blocked(a, b)]
    primitive = [(a, b) for a, b in pairs
                 if not any((x, y) != (a, b) and precedes(x, a) and precedes(y, b)
                            for x, y in pairs)]
    parent = {a: a for a in height}
    for a, b in primitive:
        merge(parent, a, b)
        for i in a[1]:
            j = (i[0], i[1] - a[0] + b[0])
            assert j in b[1]
            left = [x for x in walks[i] if precedes(a, x)]
            right = [y for y in walks[j] if precedes(b, y)]
            for x, y in zip(left, right, strict=True):
                assert x[0] - a[0] == y[0] - b[0]
                merge(parent, x, y)

    # Compare independently obtained equivalence classes with graph endpoints.
    ends, edges = {}, set()
    for key, walk in walks.items():
        for node_id, (prefix, d) in zip(walk, occurrences(truth[key]), strict=True):
            assert d == node_id[0]
            assert ends.setdefault(find(parent, node_id), prefix[-1][1]) == prefix[-1][1]
    assert len(set(ends.values())) == len(ends)
    reconstructed = {}
    for key, walk in walks.items():
        prev, total = ROOT, 0
        path = []
        for node_id in walk:
            child = ends[find(parent, node_id)]
            path.append((prev, child, node_id[0] - total))
            prev, total = child, node_id[0]
        reconstructed[key] = tuple(path)
        edges.update(path)
    assert reconstructed == truth
    assert edges == set().union(*truth.values())
    return reconstructed, wide, co


def cylinder(route_table, x, suffix):
    positions = {i for i, p in route_table.items()
                 if i[0] == x and p[len(p) - len(suffix):] == suffix}
    return lambda obs: any(i == j and i in positions for i, j, _ in obs)


def filter_data(root, table, mass, pairs):
    possible = {p[:i] for p in table.values()
                for i in range(1, len(p) + 1) if p[i-1][1] == root}
    incoming = {p[-1] for p in possible}
    results = []
    seen = set()
    for (x, _), p in table.items():
        for prefix in possible:
            if p[:len(prefix)] != prefix:
                continue
            suffix = p[len(prefix):]
            if (x, suffix) in seen:
                continue
            seen.add((x, suffix))
            dec = {a: cylinder(table, x, (a,) + suffix) for a in incoming}
            base = cylinder(table, x, suffix)
            mass0 = sum(v for o, v in mass.items() if base(o))
            assert mass0 > 0
            pi = {a: sum(v for o, v in mass.items() if f(o)) / mass0 for a, f in dec.items()}
            assert sum(pi.values()) == 1
            extracted = {}
            for k in (3, 6):
                total = sum(v for (o, t), v in pairs[k].items() if base(o) and base(t))
                assert total > 0
                extracted[k] = {(a, b): sum(v for (o, t), v in pairs[k].items()
                                             if f(o) and g(t)) / total
                                for a, f in dec.items() for b, g in dec.items()}
                assert sum(extracted[k].values()) == 1
            results.append(recover(pi, extracted))
    assert results and all(result == results[0] for result in results)
    return results[0]


def enumerate_views(switches, graph, leaves):
    truth = {}
    for h in states(switches):
        _, routes = observed(graph(h), leaves)
        for key, path in routes.items():
            assert truth.setdefault(key, path) == path
    mass, pairs = laws(switches, lambda h: observed(graph(h), leaves)[0])
    recovered, wide, co = fold(mass, truth)
    return mass, pairs, recovered, wide, co


def stacked():
    switches = [(Q(1, 3), Q(-1, 2)), (Q(1, 2), Q(1, 2)),
                (Q(1, 3), Q(-1, 2)), (Q(1, 2), Q(1, 4))]
    edges = {
        'u': (ROOT, 'u', 1), 'v': (ROOT, 'v', 2),
        'a': ('u', 'a', 4), 'b': ('v', 'b', 4),
        'y': (0, 'u1', (1, 'u2', 'v3')),
        'c': (2, 'y1', 'u7'), 'd': (3, 'v7', 'y2'),
    }

    def attach(v, h):
        entry = edges[v]
        if isinstance(entry[0], str):
            return entry
        label = evaluate(entry, h)
        return label[0], v, int(label[1])

    def graph(h):
        return {v: (a, d) for v in edges for a, _, d in (attach(v, h),)}

    leaves = 'abcd'
    mass, pairs, paths, _, _ = enumerate_views(switches, graph, leaves)
    assert len(mass) < len(states(switches))
    for v in edges:
        result = filter_data(v, paths, mass, pairs)
        if isinstance(edges[v][0], str):
            assert result == edges[v]
        else:
            def leaf_labels(tree):
                if isinstance(tree, str):
                    return tree[0], v, int(tree[1])
                bit, left, right = tree
                return bit, leaf_labels(left), leaf_labels(right)

            def reference(tree):
                # Arc triples are atoms here, unlike switch triples.
                if isinstance(tree[0], str):
                    return tree
                bit, left, right = tree
                p, r = switches[bit]
                return r, frozenset(((p, reference(left)), (1-p, reference(right))))

            assert result == reference(leaf_labels(edges[v]))
    return switches, graph, leaves


def shortcut():
    # A route following x to y to z cannot simultaneously expose the edge x to z.
    switches = [(Q(1, 2), Q(1, 3))] * 2

    def graph(h):
        return {'x': (ROOT, 1), 'y': ('x', 2), 'z': (('x', 4), ('y', 8))[h[0]],
                'a': (('y', 16), ('z', 32))[h[1]], 'b': ('z', 64),
                'out': (ROOT, 128)}

    _, _, _, wide, co = enumerate_views(switches, graph, ('a', 'b', 'out'))
    key = ('b', 1 + 2 + 8 + 64)
    assert not any(d == 1 and i == key for (i, _), d in co.items())
    assert any(d == 1 and i == key for (i, _), d in wide.items())
    assert any(wide[i, j] > 0 and (i, j) not in co for i, j in wide)


def triangle():
    for bit in (False, True):
        data = []
        for target in 'ab':
            parents = {'u': (ROOT, 1), 'v': ('u', 1), 'o': (ROOT, 1)}
            for x in 'ab':
                parents[x] = ('u', 3) if x == target and not bit else ('v', 2)
            data.append(observed(parents, 'abo')[0])
        assert data[0] == data[1]


def main():
    stacked()
    shortcut()
    triangle()
    print("Weighted skeleton recovery, path conditioning and the tied triangle pass.")


if __name__ == '__main__':
    main()
