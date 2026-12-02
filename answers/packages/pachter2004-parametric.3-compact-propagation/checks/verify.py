"""Finite integer checks for compact propagation, face enumeration and MAX CUT."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def scale(c, p):
    return tuple(c * value for value in p)


def dot(w, p):
    return sum(a * b for a, b in zip(w, p, strict=True))


def coordinate(dim, index):
    return tuple(int(j == index) for j in range(dim))


class Circuit:
    """Gate table in topological order, with point sets at leaves."""

    def __init__(self, gates, dim):
        self.gates = gates
        self.zero = (0,) * dim

    def support(self, objectives):
        scores = []
        points = []
        for kind, row in self.gates:
            if kind == "leaf":
                p = max(row, key=lambda v: tuple(dot(w, v) for w in objectives))
                score = tuple(dot(w, p) for w in objectives)
            elif kind == "hull":
                child = max(row, key=scores.__getitem__)
                p, score = points[child], scores[child]
            else:
                p = self.zero
                score = (0,) * len(objectives)
                for child in row:
                    p = add(p, points[child])
                    score = add(score, scores[child])
            points.append(p)
            scores.append(score)
        return points[-1]

    def distributions(self, hull_probabilities, leaf_probabilities):
        """Exact distributions over derivation points, unfolding at every sum."""
        table = []
        for g, (kind, row) in enumerate(self.gates):
            dist = defaultdict(Fraction)
            if kind == "leaf":
                for p, probability in zip(row, leaf_probabilities[g], strict=True):
                    dist[p] += probability
            elif kind == "hull":
                for child, probability in zip(row, hull_probabilities[g], strict=True):
                    for p, mass in table[child].items():
                        dist[p] += probability * mass
            else:
                dist[self.zero] = Fraction(1)
                for child in row:
                    combined = defaultdict(Fraction)
                    for p, q in product(dist, table[child]):
                        combined[add(p, q)] += dist[p] * table[child][q]
                    dist = combined
            table.append(dict(dist))
        return table[-1]

    def mass_projection(self, hull_probabilities, leaf_probabilities):
        masses = [Fraction(0)] * len(self.gates)
        masses[-1] = Fraction(1)
        projected = self.zero
        for g in reversed(range(len(self.gates))):
            kind, row = self.gates[g]
            mass = masses[g]
            if kind == "leaf":
                for p, share in zip(row, leaf_probabilities[g], strict=True):
                    projected = add(projected, scale(mass * share, p))
            elif kind == "hull":
                for child, share in zip(row, hull_probabilities[g], strict=True):
                    masses[child] += mass * share
            else:
                for child in row:
                    masses[child] += mass
        return projected

    def explicit_points(self):
        hulls, leaves = {}, {}
        for g, (kind, row) in enumerate(self.gates):
            if kind == "hull":
                hulls[g] = [Fraction(1, len(row))] * len(row)
            elif kind == "leaf":
                leaves[g] = [Fraction(1, len(row))] * len(row)
        return set(self.distributions(hulls, leaves))


def planar_hull(points):
    def turn(a, b, c):
        return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])

    points = sorted(set(points))
    if len(points) <= 1:
        return points
    chains = []
    for order in (points, reversed(points)):
        chain = []
        for p in order:
            while len(chain) > 1 and turn(*chain[-2:], p) <= 0:
                chain.pop()
            chain.append(p)
        chains.extend(chain[:-1])
    return chains


def oracle_faces(circuit, num_binary, ends):
    """Enumerate using the paper's endpoint tests for up to two free coordinates."""
    dim = len(circuit.zero)
    binary = [coordinate(dim, j) for j in range(num_binary)]
    free = [coordinate(dim, j) for j in range(num_binary, dim)]

    def visit(depth, exposure, target):
        first = circuit.support([exposure, *free])
        if dot(exposure, first) != target:
            return
        if depth < num_binary:
            lo, hi = ends[depth]
            yield from visit(depth + 1, add(exposure, scale(-1, binary[depth])), target - lo)
            if hi != lo:
                yield from visit(depth + 1, add(exposure, binary[depth]), target + hi)
            return
        if not free:
            yield first
            return
        if len(free) == 1:
            yield from set([first, circuit.support([exposure, scale(-1, free[0])])])
            return

        def optimize(a, b):
            direction = add(scale(a, free[0]), scale(b, free[1]))
            return circuit.support([exposure, direction, *free])[-2:]

        known = {optimize(1, 0), optimize(-1, 0), optimize(0, 1), optimize(0, -1)}
        while True:
            hull = planar_hull(known)
            grew = False
            if len(hull) > 1:
                for (x0, y0), (x1, y1) in zip(hull, hull[1:] + hull[:1], strict=True):
                    a, b = y1 - y0, x0 - x1
                    p = optimize(a, b)
                    if a * p[0] + b * p[1] > a * x0 + b * y0:
                        known.add(p)
                        grew = True
            if not grew:
                for projected in hull:
                    yield first[:num_binary] + projected
                break

    return set(visit(0, circuit.zero, 0))


def encoded_maxcut(n, edges, target):
    """Layered polynomial-size path graph of the reduction."""
    d = len(edges)
    radius = 2 * target - 1
    zero = (0,) * d
    layers = [[("start", "Z", (radius - 2,) * d), ("start", "Q0", zero)]]
    for i in range(max(n, d)):
        arcs = []
        if i < n:
            signs = tuple(int(u == i) - int(v == i) for u, v in edges)
            arcs.extend(("Z", "Z", tuple(abs(x) + s * x for x in signs)) for s in (-1, 1))
        else:
            arcs.append(("Z", "Z", zero))
        if i < d:
            baseline = scale(radius, coordinate(d, i))
            arcs += [("Q0", "Q0", baseline), ("Q1", "Q1", baseline),
                     ("Q0", "Q1", zero), ("Q0", "Q1", scale(2, baseline))]
        else:
            arcs += [("Q0", "Q0", zero), ("Q1", "Q1", zero)]
        layers.append(arcs)
    layers.append([("Z", "end", zero), ("Q1", "end", zero)])

    expanded = []
    for arcs in layers:
        chain_length = max(2, max(sum(label) for _, _, label in arcs))
        middle = [[] for _ in range(chain_length)]
        for index, (u, v, label) in enumerate(arcs):
            units = [coordinate(d, j) for j, count in enumerate(label) for _ in range(count)]
            units.extend([zero] * (chain_length - len(units)))
            vertices = [u] + [index] * (chain_length - 1) + [v]
            for k, unit in enumerate(units):
                middle[k].append((vertices[k], vertices[k + 1], unit))
        expanded.extend(middle)
    return expanded


def path_points(layers, dim):
    current = {"start": {(0,) * dim}}
    for arcs in layers:
        assert len({u for u, _, _ in arcs}) <= 6
        assert len({v for _, v, _ in arcs}) <= 6
        assert len({(u, v) for u, v, _ in arcs}) == len(arcs)
        next_layer = defaultdict(set)
        for u, v, step in arcs:
            assert min(step) >= 0 and sum(step) <= 1
            for p in current.get(u, ()):
                next_layer[v].add(add(p, step))
        current = next_layer
    return current["end"]


def check_graph(n, edges, target):
    dim = len(edges)
    radius = 2 * target - 1
    center = (radius,) * dim
    q_verts = {add(center, scale(sign * radius, coordinate(dim, j)))
               for j, sign in product(range(dim), (-1, 1))}
    signs = list(product((-1, 1), repeat=n))
    cuts = [sum(s[u] != s[v] for u, v in edges) for s in signs]
    z_points = {tuple(radius + s[u] - s[v] for u, v in edges) for s in signs}
    actual = path_points(encoded_maxcut(n, edges, target), dim)
    assert actual == q_verts | z_points
    assert all(sum(abs(x - radius) for x in p) <= radius for p in actual) == (max(cuts) < target)
    for j, sign in product(range(dim), (-1, 1)):
        direction = scale(sign, coordinate(dim, j))
        best = dot(direction, add(center, scale(radius, direction)))
        assert sum(dot(direction, p) == best for p in actual) == 1


def main():
    rng = Random(20261202)
    projected_cases = fiber_cases = graph_cases = 0
    for _ in range(140):
        gates = [("leaf", tuple((rng.randrange(-2, 3), rng.randrange(-3, 4))
                                for _ in range(2))) for _ in range(3)]
        for i in range(3, 9):
            gates.append((rng.choice(("hull", "sum")), (rng.randrange(i), rng.randrange(i))))
        c = Circuit(gates, 2)
        hulls, leaves = {}, {}
        for g, (kind, row) in enumerate(gates):
            p = Fraction(rng.randrange(1, 8), 8)
            if kind == "hull":
                hulls[g] = (p, 1 - p)
            elif kind == "leaf":
                leaves[g] = (p, 1 - p)
        dist = c.distributions(hulls, leaves)
        expectation = tuple(sum(weight * point[j] for point, weight in dist.items()) for j in range(2))
        assert sum(dist.values()) == 1
        assert expectation == c.mass_projection(hulls, leaves)
        w = (rng.randrange(-4, 5), rng.randrange(-4, 5))
        assert dot(w, c.support([w])) == max(dot(w, p) for p in dist)
        projected_cases += 1

    for _ in range(130):
        b, k = rng.randrange(5), rng.randrange(3)
        d = b + k
        points = {tuple(rng.randrange(2) for _ in range(b)) + tuple(rng.randrange(-4, 5)
                                                                  for _ in range(k))
                  for _ in range(25)}
        leaves = [("leaf", (p,)) for p in sorted(points)]
        c = Circuit(leaves + [("hull", tuple(range(len(leaves))))], d)
        prefixes = defaultdict(list)
        for p in points:
            prefixes[p[:b]].append(p[b:])
        expected = set()
        for prefix, part in prefixes.items():
            sub = planar_hull(part) if k == 2 else [min(part), max(part)]
            expected.update(prefix + v for v in sub)
        assert oracle_faces(c, b, [(0, 1)] * b) == expected
        fiber_cases += 1

    base = list(combinations(range(4), 2))
    for mask in product((False, True), repeat=len(base)):
        edges = [e for e, present in zip(base, mask, strict=True) if present]
        for target in range(2, len(edges) + 1):
            check_graph(4, edges, target)
            graph_cases += 1
    for _ in range(25):
        n = rng.randrange(4, 8)
        edges = [e for e in combinations(range(n), 2) if rng.random() < 0.45]
        if len(edges) >= 2:
            check_graph(n, edges, rng.randrange(2, len(edges) + 1))
            graph_cases += 1
    print(f"Checked {projected_cases} shared circuits, {fiber_cases} mixed-coordinate hulls, "
          f"and {graph_cases} layered MAX CUT instances")


if __name__ == "__main__":
    main()
