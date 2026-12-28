"""Test the Boolean drawing criterion by independent rational geometry."""
from itertools import combinations, product, permutations


def turn(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def between(p, a, b):
    return (turn(a, b, p) == 0 and
            all(min(x, y) <= z <= max(x, y) for x, y, z in zip(a, b, p)))


def draws(paths):
    """Compare vertex incidences, proper crossings and degenerate contacts."""
    location = {}
    edges = []
    for path in paths:
        for v, point in path:
            if location.setdefault(v, point) != point:
                return False
        edges.extend((a, b) for (a, _), (b, _) in zip(path, path[1:]))
    if len(set(location.values())) != len(location):
        return False
    for a, b in edges:
        if any(v not in (a, b) and between(pt, location[a], location[b])
               for v, pt in location.items()):
            return False
    for (a, b), (c, d) in combinations(edges, 2):
        p, q, u, v = (location[z] for z in (a, b, c, d))
        if turn(p, q, u) * turn(p, q, v) < 0 and turn(u, v, p) * turn(u, v, q) < 0:
            return False
    return True


def conflicts(options):
    """Return forbidden values and pairs, the clauses of the Boolean formula."""
    return [(i, b, j, c)
            for i, row in enumerate(options) for j in range(i, len(options))
            for b, path in enumerate(row) for c, other in enumerate(options[j])
            if (i < j or b == c) and not draws([path] if i == j else [path, other])]


def check_choices(profiles, edges, labels, vectors, witness=None):
    def point(bitset):
        return tuple(sum(vectors[s][i] for s in bitset) for i in range(2))

    def path(i, a, b, order):
        active = profiles[a]
        points = [(a, point(active))]
        for k, s in enumerate(order):
            active = active ^ {s}
            u = b if k + 1 == len(order) else (i, k)
            p = point(active)
            d = 1 if s in active else -1
            assert all(p[j] - points[-1][1][j] == d * vectors[s][j] for j in range(2))
            points.append((u, p))
        assert active == profiles[b]
        return points

    orders = [list(permutations(tags)) for tags in labels]
    assert all(len(row) <= 2 for row in orders)
    options = [[path(i, a, b, order) for order in orders[i]] for i, (a, b) in enumerate(edges)]
    clauses = conflicts(options)
    sat = []
    for p in product(*(range(len(row)) for row in options)):
        passes = all(p[i] != x or p[j] != y for i, x, j, y in clauses)
        assert passes == draws([row[z] for row, z in zip(options, p)])
        if passes:
            sat.append(tuple("".join(row[z]) for row, z in zip(orders, p)))
    if witness is None:
        assert not sat
    else:
        assert witness in sat and clauses
