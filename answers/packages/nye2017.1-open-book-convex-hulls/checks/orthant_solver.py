#!/usr/bin/env python3
"""Exact finite hulls in arbitrary finite two-dimensional CAT(0) orthant spaces.

The link is a finite simple triangle-free graph. Each graph edge represents a
Euclidean quadrant; graph vertices represent common rays. Coordinates are
fractions, and pendant Euclidean factors are not included. No floating point,
optimization solver, or approximation tolerance is used.

This executable is independently checked reference code, not extracted Lean.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations


def point(values):
    return tuple(F(x) for x in values)


def support(p):
    return tuple(i for i, x in enumerate(p) if x)


@dataclass(frozen=True)
class Update:
    source: int
    target: int
    observation: int
    c: F
    d: F

    def apply(self, radius):
        return self.d * radius / (self.c + radius)

    def reciprocal(self, value):
        return self.c / self.d * value + 1 / self.d


class OrthantSpace:
    def __init__(self, rays, edges):
        self.rays = rays
        self.edges = frozenset(tuple(sorted(e)) for e in edges)
        self.adj = [set() for _ in range(rays)]
        for u, v in self.edges:
            if not (0 <= u < v < rays):
                raise ValueError("Edges must join distinct valid rays")
            self.adj[u].add(v)
            self.adj[v].add(u)
        if any(self.adj[u] & self.adj[v] for u, v in self.edges):
            raise ValueError("A two-dimensional CAT(0) orthant link is triangle-free")

    def validate(self, p):
        if len(p) != self.rays or any(x < 0 for x in p):
            raise ValueError("Nonnegative coordinates with the correct dimension are required")
        s = support(p)
        if len(s) > 2 or (len(s) == 2 and tuple(s) not in self.edges):
            raise ValueError("Point is not in a cell")

    def axis_point(self, ray, radius=1):
        return tuple(F(radius) if i == ray else F(0) for i in range(self.rays))

    def crossings(self, p, q):
        """Return all positive ray crossings and whether the geodesic contains O.

        Endpoint ray points are returned too. For disjoint interior supports,
        a short link route traverses one intervening edge; its determinant is
        positive exactly when its angular length is below pi.
        """
        sp, sq = support(p), support(q)
        found = {}
        if len(sp) == 1:
            found[sp[0]] = p[sp[0]]
        if len(sq) == 1:
            found[sq[0]] = max(found.get(sq[0], F(0)), q[sq[0]])
        if not sp or not sq:
            return found, True
        if len(set(sp) | set(sq)) <= 2:
            both = tuple(sorted(set(sp) | set(sq)))
            if len(both) == 1 or both in self.edges:
                return found, False
        if len(sp) == len(sq) == 1:
            return found, True
        if len(sp) == 1 or len(sq) == 1:
            if len(sq) == 1:
                p, q, sp, sq = q, p, sq, sp
            h = sp[0]
            neighbors = [u for u in sq if u in self.adj[h]]
            if not neighbors:
                return found, True
            assert len(neighbors) == 1
            u = neighbors[0]
            v = next(v for v in sq if v != u)
            found[u] = q[u] * p[h] / (q[v] + p[h])
            return found, False
        shared = set(sp) & set(sq)
        if shared:
            w = next(iter(shared))
            u = next(u for u in sp if u != w)
            v = next(v for v in sq if v != w)
            found[w] = (q[v] * p[w] + p[u] * q[w]) / (p[u] + q[v])
            return found, False
        routes = []
        for u in sp:
            v = next(v for v in sp if v != u)
            for w in sq:
                t = next(t for t in sq if t != w)
                if w in self.adj[u]:
                    determinant = p[u] * q[w] - p[v] * q[t]
                    if determinant > 0:
                        routes.append({
                            u: determinant / (p[v] + q[w]),
                            w: determinant / (p[u] + q[t]),
                        })
        assert len(routes) <= 1, "CAT(1) gives a unique route shorter than pi"
        return (routes[0], False) if routes else (found, True)

    def updates(self, observations):
        edges = []
        for j, p in enumerate(observations):
            s = support(p)
            if len(s) != 2:
                continue
            for u in s:
                v = next(v for v in s if v != u)
                for h in sorted(self.adj[u] - {v}):
                    edges.append(Update(h, u, j, p[v], p[u]))
        return tuple(edges)


def planar_hull(points):
    """Exact monotone-chain hull, preserving one or two point degeneracies."""
    pts = sorted(set(points))
    if len(pts) <= 1:
        return pts
    if len(pts[0]) < 2:
        return [pts[0], pts[-1]] if pts[0] != pts[-1] else [pts[0]]
    def turn(a, b, c):
        return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
    lower, upper = [], []
    for p in pts:
        while len(lower) >= 2 and turn(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    for p in reversed(pts):
        while len(upper) >= 2 and turn(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def hull(space, observations):
    observations = tuple(point(p) for p in observations)
    for p in observations:
        space.validate(p)
    updates = space.updates(observations)
    seeds = []  # (ray, radius, original-pair indices); -1 means an original point.
    origin = any(not support(p) for p in observations)
    origin_reason = ("observation",) if origin else None
    for j, p in enumerate(observations):
        if len(support(p)) == 1:
            u = support(p)[0]
            seeds.append((u, p[u], (j, -1)))
    for i, j in combinations(range(len(observations)), 2):
        crossing, cone = space.crossings(observations[i], observations[j])
        if cone:
            origin, origin_reason = True, ("original_pair", i, j)
        for u, r in sorted(crossing.items()):
            seeds.append((u, r, (i, j)))

    # Finite link closure: an update creates its target direction regardless
    # of source radius. The resulting active directions are exactly LMO's
    # link hull vertices. Cone tests use constructed directions, not closure.
    active = {u for u, r, witness in seeds}
    for _ in range(space.rays):
        enlarged = active | {e.target for e in updates if e.source in active}
        if enlarged == active:
            break
        active = enlarged
    for u, v in combinations(sorted(active), 2):
        if v not in space.adj[u]:
            origin, origin_reason = True, ("active_pair", u, v)
    for u in sorted(active):
        for j, p in enumerate(observations):
            if space.crossings(space.axis_point(u), p)[1]:
                origin, origin_reason = True, ("active_observation", u, j)

    outer, inner, traces = {}, {}, {}
    for index, (u, r, witness) in enumerate(seeds):
        if u not in outer or r > outer[u]:
            outer[u], traces[u] = r, (index, ())
        inner[u] = min(inner.get(u, r), r)
    # A conservative fixed count, even for empty active sets. Two tight
    # predecessor steps decrease reciprocal rank, proving <2N attainment.
    history = []
    for _ in range(2 * space.rays):
        old_outer, old_inner, old_traces = outer.copy(), inner.copy(), traces.copy()
        for j, e in enumerate(updates):
            if e.source in old_outer:
                candidate = e.apply(old_outer[e.source])
                if e.target not in outer or candidate > outer[e.target]:
                    outer[e.target] = candidate
                    seed, path = old_traces[e.source]
                    traces[e.target] = (seed, path + (j,))
            if not origin and e.source in old_inner:
                candidate = e.apply(old_inner[e.source])
                if e.target not in inner or candidate < inner[e.target]:
                    inner[e.target] = candidate
        history.append((outer.copy(), inner.copy()))
    if origin:
        inner = {u: F(0) for u in outer}
    assert set(outer) == active
    if not origin:
        assert len(active) <= 2
    cells = sorted(space.edges) + [(u,) for u in range(space.rays) if not space.adj[u]]
    if not cells and origin:
        cells = [()]
    polygons = {}
    for cell in cells:
        local = [tuple(p[u] for u in cell) for p in observations
                 if set(support(p)).issubset(cell)]
        if origin:
            local.append(tuple(F(0) for _ in cell))
        for u in cell:
            if u in outer:
                for r in (inner[u], outer[u]):
                    local.append(tuple(r if v == u else F(0) for v in cell))
        if local:
            polygons[cell] = planar_hull(local)
    return {
        "observations": observations, "seeds": tuple(seeds), "updates": updates,
        "origin": origin, "origin_reason": origin_reason, "active": active,
        "outer": outer, "inner": inner, "traces": traces, "polygons": polygons,
        "rounds": 2 * space.rays, "history": history,
    }


def verify(space, result):
    """Check attained outer witnesses and closure under every boundary update.

    Origin flags and inner extrema are recomputed from exact input, avoiding
    trust in a claimed flag or an omitted update. Whole-polygon completeness
    uses LMO's proved skeleton theorem, as stated in the manuscript.
    """
    fresh = hull(space, result["observations"])
    for key in ("seeds", "updates", "origin", "active", "outer", "inner", "polygons"):
        if result[key] != fresh[key]:
            return False
    for u, (seed_index, path) in result["traces"].items():
        ray, r, witness = result["seeds"][seed_index]
        if len(path) > result["rounds"]:
            return False
        for edge_index in path:
            e = result["updates"][edge_index]
            if ray != e.source:
                return False
            ray, r = e.target, e.apply(r)
        if ray != u or r != result["outer"][u]:
            return False
    for e in result["updates"]:
        if e.source in result["outer"]:
            if e.apply(result["outer"][e.source]) > result["outer"][e.target]:
                return False
            if not result["origin"] and e.apply(result["inner"][e.source]) < result["inner"][e.target]:
                return False
    return True
