"""Unweighted disk fillings and exact COOP reconstruction in the given gap order."""

from collections import defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse
import json

from boundary_dual import Embedding, distances, validate


def rational(x):
    if isinstance(x, bool) or not isinstance(x, (int, str, Fraction)):
        raise ValueError("Use integers or quoted fractions for exact edge lengths")
    return Fraction(x)


def rational_matrix(rows):
    n = len(rows)
    if not n or any(len(row) != n for row in rows):
        raise ValueError("Expected a square nonempty matrix")
    d = tuple(tuple(rational(x) for x in row) for row in rows)
    if any(d[i][i] != 0 for i in range(n)) or any(
            d[i][j] != d[j][i] or d[i][j] < 0 for i, j in combinations(range(n), 2)):
        raise ValueError("Expected a symmetric nonnegative matrix with zero diagonal")
    return d


def matrix(n, weights):
    """Sum the weighted circular splits. Gap i follows terminal i."""
    degree = [0] * n
    column = [[0] * n for _ in range(n)]
    for (i, j), w in weights.items():
        if not (0 <= i < j < n and w >= 0):
            raise ValueError("Invalid pair of gaps or negative weight")
        degree[i] += w
        degree[j] += w
        column[j][i] = w
    d = [[0] * n for _ in range(n)]
    for j in range(n - 1):
        internal = 0
        for i in range(j, -1, -1):
            internal += column[j][i]
            d[i][j + 1] = d[j + 1][i] = d[i][j] + degree[j] - 2 * internal
    return tuple(map(tuple, d))


def coefficients(d):
    n = len(d)
    weights = {}
    for i, j in combinations(range(n), 2):
        a, b = (i + 1) % n, (j + 1) % n
        w = Fraction(d[i][j] + d[a][b] - d[i][b] - d[a][j], 2)
        if w < 0:
            raise ValueError("Negative circular split coefficient")
        if w:
            weights[i, j] = w
    if matrix(n, weights) != d:
        raise ValueError("Not a circular split metric in the prescribed order")
    return weights



def pair(x, y):
    return (x, y) if x < y else (y, x)


def chain(left, right, chords):
    """Longest matching increasing in both supplied orders."""
    scores = [0] * (len(right) + 1)
    for x in left:
        old = scores
        scores = [0]
        for j, y in enumerate(right):
            scores.append(max(scores[-1], old[j + 1],
                              old[j] + int(pair(x, y) in chords)))
    return scores[-1]


def requirements(n, chords):
    """Gap separation, computed using the open arcs between the gaps."""
    d = [[0] * n for _ in range(n)]
    for i, j in combinations(range(n), 2):
        right = [*range(i - 1, -1, -1), *range(n - 1, j, -1)]
        d[i][j] = d[j][i] = 1 + chain(range(i + 1, j), right, chords)
    return tuple(map(tuple, d))


def adjacency(faces):
    graph = defaultdict(set)
    for face in faces:
        for a, b in combinations(face, 2):
            graph[a].add(b)
            graph[b].add(a)
    return graph


def hops(graph, start):
    pending = deque([start])
    seen = {start: 0}
    while pending:
        x = pending.popleft()
        for y in graph[x] - seen.keys():
            seen[y] = seen[x] + 1
            pending.append(y)
    return seen


def boundary_distances(faces, n):
    graph = adjacency(faces)
    return tuple(tuple(row[j] for j in range(n))
                 for row in (hops(graph, i) for i in range(n)))


def dominates(values, need):
    return all(values[i][j] >= need[i][j] for i, j in combinations(range(len(need)), 2))


@dataclass(frozen=True)
class Patch:
    rim: int
    faces: tuple

    @property
    def cost(self):
        return (len(self.faces) - self.rim + 2) // 2

    def relabel(self, rim, interior):
        def lift(i):
            return rim[i] if i < self.rim else interior + i - self.rim
        return tuple(tuple(lift(x) for x in f) for f in self.faces)


def merge_table(left, right, a, b, seam):
    n = a + b
    target = [[0] * n for _ in range(n)]
    for i in range(a + 1):
        target[i][:a + 1] = left[i][:a + 1]
    for i in range(b + 1):
        for j in range(b + 1):
            target[(a + i) % n][(a + j) % n] = right[i][j]
    for i in range(1, a):
        for j in range(1, b):
            target[i][a + j] = target[a + j][i] = min(
                left[i][-k] + right[j][(b + k) % (b + seam)] for k in range(seam + 1))
    return tuple(map(tuple, target))


def rotations(tab):
    n = len(tab)
    for i in range(n):
        order = [*range(i, n), *range(i)]
        yield tuple(tuple(tab[x][y] for y in order) for x in order), i


@lru_cache(maxsize=None)
def generated(n, cost):
    """Return new boundary tables at this cost, indexed by oriented gap order."""
    if n < 3 or cost < 0:
        return {}
    if n == 3:
        if cost:
            return {}
        face = ((0, 1, 2),)
        return {boundary_distances(face, 3): Patch(3, face)}
    less = {d for k in range(cost) for d in generated(n, k)}
    result = {}
    for a in range(2, n - 1):
        b = n - a
        for seam in range(1, min(a, b, cost + 1) + 1):
            for k in range(cost - seam + 2):
                m = cost - seam + 1 - k
                lefts = generated(a + seam, k)
                rights = generated(b + seam, m)
                for d, u in lefts.items():
                    if d[0][a] != seam:
                        continue
                    for e, v in rights.items():
                        if e[0][b] != seam:
                            continue
                        row = merge_table(d, e, a, b, seam)
                        if row in result or row in less:
                            continue
                        middle = list(range(n, n + seam - 1))
                        f = u.relabel([*range(a + 1), *reversed(middle)], n + seam - 1)
                        g = v.relabel([*range(a, n), 0, *middle], n + seam - 1 + k)
                        patch = Patch(n, f + g)
                        for rotated, shift in rotations(row):
                            if rotated not in result and rotated not in less:
                                rim = [(i - shift) % n for i in range(n)]
                                result[rotated] = Patch(n, patch.relabel(rim, n))
    return result


def optimum(need, cap=None):
    n = len(need)
    if n < 3:
        raise ValueError("At least three gaps are required")
    if cap is None:
        cap = 1 + n * (max(map(max, need)) // 2)
    for f in range(cap + 1):
        for d, patch in generated(n, f).items():
            if dominates(d, need):
                return patch
    return None


def simple(route):
    path, present = [], set()
    for x in route:
        if x in present:
            while path[-1] != x:
                present.remove(path.pop())
        else:
            path.append(x)
            present.add(x)
    return tuple(path)


def peel(rim, faces, support):
    """Construct the walks by the shelling recursion."""
    if not support:
        return {}
    u, v = rim[0], rim[-1]
    side = pair(u, v)
    routes = {side: side} if side in support else {}
    rest = support - {side}
    if not rest:
        return routes
    vertex = next(f for f in faces if u in f and v in f)
    x, = set(vertex) - {u, v}
    other = faces - {vertex}
    if x in rim:
        i = rim.index(x)
        ends = set(rim[:i + 1])
        left = {e for e in rest if set(e) <= ends}
        right = {e for e in rest if set(e) <= set(rim[i:])}
        if left | right != rest:
            raise ValueError("A demand crosses a disk diagonal")
        graph = adjacency(other)
        reached = {u}
        pending = [u]
        for a in pending:
            for b in graph[a] - reached - {x}:
                reached.add(b)
                pending.append(b)
        first = {f for f in other if reached.intersection(f)}
        routes.update(peel(rim[:i + 1], first, left))
        routes.update(peel(rim[i:], other - first, right))
        return routes

    height = hops(adjacency(other), x)
    pos = {y: i for i, y in enumerate(rim)}
    ordered = {pair(pos[a], pos[b]) for a, b in rest}
    chosen = set()
    for a, b in ordered:
        for i in range(a + 1, b):
            k = chain(range(a + 1, i), range(b - 1, i, -1), ordered) + 1
            if k > height[rim[i]]:
                raise ValueError("A nested packing exceeds the available depth")
            if k == height[rim[i]]:
                chosen.add(pair(rim[a], rim[b]))
                break
    spokes = {pair(y, x) for e in chosen for y in e}
    child = peel(rim + (x,), other, (rest - chosen) | spokes)

    def strand(a, b):
        path = child[pair(a, b)]
        return path if a < b else path[::-1]

    routes.update({e: child[e] for e in rest - chosen})
    for a, b in chosen:
        routes[a, b] = simple(strand(a, x)[:-1] + strand(x, b))
    return routes


def check_routes(pathways, patch):
    """Solve every interval's implication system on the supplied walks."""
    n = patch.rim
    graph = adjacency(patch.faces)
    for (a, b), path in pathways.items():
        if path[0] != a or path[-1] != b or any(
                y not in graph[x] for x, y in zip(path, path[1:])):
            raise ValueError("Invalid walk")
    for i, j in combinations(range(n), 2):
        side = set(range(i, j))
        force = defaultdict(set)
        for (a, b), path in pathways.items():
            for x, y in zip(path, path[1:]):
                if (a in side) <= (b in side):
                    force[x].add(y)
                if (b in side) <= (a in side):
                    force[y].add(x)
        todo = list(side)
        for x in todo:
            for y in force[x] - side:
                if y < n:
                    raise ValueError("A boundary bit is forced to change")
                side.add(y)
                todo.append(y)


def dual(patch, paths, prices):
    """Use the load at each triangulation edge as its dual edge length."""
    loads = defaultdict(Fraction)
    for e, route in paths.items():
        for a, b in zip(route, route[1:]):
            loads[pair(a, b)] += prices[e]
    n = patch.rim
    edges = []
    rotations = [[] for _ in range(n + len(patch.faces))]
    sides = {}
    for v, f in enumerate(patch.faces, n):
        for x, y in zip(f, f[1:] + f[:1]):
            if (x, y) in sides:
                raise ValueError("Repeated oriented triangle edge")
            sides[x, y] = v
    darts = {}
    for (x, y), a in sides.items():
        if (x, y) in darts:
            continue
        b = sides.get((y, x))
        if b is None:
            if x >= n or y != (x + 1) % n:
                raise ValueError("Unexpected boundary")
            b = y
            rotations[b].append(2 * len(edges) + 1)
        darts[x, y] = 2 * len(edges)
        darts[y, x] = 2 * len(edges) + 1
        edges.append((a, b, loads[pair(x, y)]))
    for v, f in enumerate(patch.faces, n):
        rotations[v] = [darts[x, y] for x, y in zip(f, f[1:] + f[:1])]
    return Embedding(tuple(edges), tuple(map(tuple, rotations)), tuple(range(n)))


def realize(rows, contour=False):
    d = rational_matrix(rows)
    n = len(d)
    prices = coefficients(d)
    need = requirements(n, set(prices))
    if contour:
        from contours import shallow
        patch = shallow(need)
    else:
        patch = optimum(need)
    paths = peel(tuple(range(n)), set(patch.faces), set(prices))
    check_routes(paths, patch)
    g = dual(patch, paths, prices)
    validate(g)
    if g.bounded_faces != patch.cost:
        raise ValueError("Dual rank and filling size differ")
    for i in range(n):
        row = distances(g.edges, i)
        if any(row[j] != d[i][j] for j in range(n)):
            raise ValueError("Incorrect terminal distances")
    return g


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON matrix of integers or quoted fractions")
    parser.add_argument("--contour", action="store_true", help="Use the bounded-depth search")
    args = parser.parse_args()
    g = realize(json.loads(args.input.read_text()), args.contour)
    print(json.dumps({
        "bounded_faces": g.bounded_faces,
        "edges": [[a, b, str(c)] for a, b, c in g.edges],
        "rotations": g.rotations,
        "terminals": g.terminals,
    }, indent=2))


if __name__ == "__main__":
    main()
