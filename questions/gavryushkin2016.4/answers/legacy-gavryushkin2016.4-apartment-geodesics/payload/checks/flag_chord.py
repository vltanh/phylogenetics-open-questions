"""Exact spectral lower bounds and complete chord-attainment certificates.

The basis is adapted to both endpoint partition flags.  Its vectors need not
be graph edges.  Every threshold span of the affine diagonal chord is tested
as an actual partition subspace.  Acceptance certifies the global t-space
geodesic; rejection certifies strictness of this particular lower bound,
not nonexistence of a geodesic or hardness of the remaining problem.

All arithmetic uses fractions.Fraction; no optimization oracle is used.
"""
from __future__ import annotations

from fractions import Fraction as Q
from itertools import combinations
import json
import sys

from apartment import (Node, UnionFind, breakpoints, encode, leaves,
                       normalize, parse, squared_distance)


def transpose(a):
    return list(map(list, zip(*a)))


def rref(a, width=None):
    """Exact row reduction, retaining the original number of columns."""
    width = len(a[0]) if a else (width or 0)
    out = [[Q(x) for x in row] for row in a]
    pivots = []
    for col in range(width):
        pivot = next((i for i in range(len(pivots), len(out))
                      if out[i][col]), None)
        if pivot is None:
            continue
        k = len(pivots)
        out[k], out[pivot] = out[pivot], out[k]
        v = out[k][col]
        out[k] = [x / v for x in out[k]]
        for i in range(len(out)):
            if i != k and out[i][col]:
                v = out[i][col]
                out[i] = [x - v * y for x, y in zip(out[i], out[k])]
        pivots.append(col)
        if len(pivots) == len(out):
            break
    return out, pivots


def nullspace(a, width=None):
    z, pivots = rref(a, width)
    width = len(z[0]) if z else (width or 0)
    result = []
    for col in range(width):
        if col in pivots:
            continue
        v = [Q(0)] * width
        v[col] = Q(1)
        for row, p in enumerate(pivots):
            v[p] = -z[row][col]
        result.append(v)
    return result


def inverse(a):
    n = len(a)
    z, pivots = rref([list(row) + [Q(i == j) for j in range(n)]
                      for i, row in enumerate(a)])
    if pivots[:n] != list(range(n)):
        raise ValueError("Singular matrix")
    return [row[n:] for row in z]


def matrix_vector(a, v):
    return [sum((x * y for x, y in zip(row, v)), Q(0)) for row in a]


def event_flag(t, vertices):
    """A complete refinement of the time-tree partition flag.

    Multifurcations and simultaneous events acquire repeated time values.
    The answer does not depend on this choice of refinement.
    """
    events = []

    def visit(x):
        if isinstance(x, int):
            return x
        reps = [visit(c) for c in x.children]
        root = min(reps)
        events.extend((x.time, tuple(sorted((root, v))))
                      for v in reps if v != root)
        return root

    visit(normalize(t))
    events.sort()
    d = len(vertices) - 1
    index = {v: i for i, v in enumerate(vertices)}
    vectors = [[Q(int(index[u] == k) - int(index[v] == k))
                for k in range(d)] for _, (u, v) in events]
    if len(vectors) != d:
        raise ValueError("A tree needs at least two distinct leaf labels")
    return [time for time, _ in events], vectors


def common_flag_basis(t, r):
    """Construct the relative permutation and one simultaneous flag basis.

    Each of O(n^2) intersections uses O(n^3) exact field operations.
    Intersections are discarded immediately, keeping O(n^2) storage.
    """
    vertices = sorted(leaves(t))
    if len(vertices) < 2 or sorted(leaves(r)) != vertices:
        raise ValueError("Trees must share at least two distinct leaf labels")
    alpha, av = event_flag(t, vertices)
    beta, bv = event_flag(r, vertices)
    d = len(alpha)
    ainv = inverse(transpose(av))
    ranks = [[0] * (d + 1) for _ in range(d + 1)]
    chosen, permutation = [], []
    for i in range(1, d + 1):
        for j in range(1, d + 1):
            columns = av[:i] + [[-x for x in col] for col in bv[:j]]
            kernel = nullspace(transpose(columns))
            ranks[i][j] = len(kernel)
            increment = (ranks[i][j] - ranks[i - 1][j]
                         - ranks[i][j - 1] + ranks[i - 1][j - 1])
            if increment not in (0, 1):
                raise AssertionError("Invalid relative flag rank increment")
            if increment:
                intersection = [
                    [sum((av[k][q] * z[k] for k in range(i)), Q(0))
                     for q in range(d)] for z in kernel]
                vector = next(v for v in intersection
                              if matrix_vector(ainv, v)[i - 1])
                chosen.append(vector)
                permutation.append(j - 1)
    if len(chosen) != d or sorted(permutation) != list(range(d)):
        raise AssertionError("Relative positions are not a permutation")
    basis = transpose(chosen)
    binv = inverse(basis)
    return {"vertices": vertices, "basis": basis, "inverse": binv,
            "permutation": permutation, "rank_table": ranks,
            "start_times": alpha,
            "end_times": [beta[j] for j in permutation]}


def partition_prefixes(cert, times, reconstruct_tree=False):
    """Recognize all whole-time prefix spans in O(n^3) exact operations.

    In root-difference coordinates, the last taxon's dual column is zero.
    A difference e_u-e_v is in a selected span exactly when all unselected
    dual rows agree at u and v.  The maximum rank of a differing row is the
    first prefix where this difference belongs to the span.
    """
    vertices = cert["vertices"]
    n, d = len(vertices), len(times)
    order = sorted(range(d), key=lambda k: (times[k], k))
    position = {k: p + 1 for p, k in enumerate(order)}
    dual = [row + [Q(0)] for row in cert["inverse"]]
    buckets = [[] for _ in range(d + 1)]
    for u, v in combinations(range(n), 2):
        level = max((position[k] for k in range(d)
                     if dual[k][u] != dual[k][v]), default=0)
        buckets[level].append((u, v))
    uf = UnionFind(range(n))
    components = n
    current_trees = {i: vertices[i] for i in range(n)}
    prefix = []
    for k, index in enumerate(order, 1):
        prefix.append(index)
        old = ({uf.find(i): current_trees[uf.find(i)] for i in range(n)}
               if reconstruct_tree else {})
        for u, v in buckets[k]:
            components -= int(uf.union(u, v))
        # Only complete equal-eigenvalue groups are spectral subspaces.
        if k < d and times[index] == times[order[k]]:
            if reconstruct_tree:
                # Keep old roots valid while an equal-time group is joined.
                groups = {}
                for root, tree in old.items():
                    groups.setdefault(uf.find(root), []).append(tree)
                current_trees = {
                    root: (trees[0] if len(trees) == 1 else
                           Node(times[index], tuple(trees)))
                    for root, trees in groups.items()}
            continue
        if components != n - k:
            classes = {}
            for v in range(n):
                classes.setdefault(uf.find(v), []).append(vertices[v])
            return {"valid": False, "prefix_indices": list(prefix),
                    "dimension": k, "class_count": components,
                    "classes": list(classes.values())}
        if reconstruct_tree:
            groups = {}
            for root, tree in old.items():
                groups.setdefault(uf.find(root), []).append(tree)
            current_trees = {
                root: (trees[0] if len(trees) == 1 else
                       Node(times[index], tuple(trees)))
                for root, trees in groups.items()}
    return {"valid": True,
            "tree": normalize(current_trees[uf.find(0)])
                    if reconstruct_tree else None}


def chord_at(cert, parameter):
    s = Q(parameter)
    if not 0 <= s <= 1:
        raise ValueError("Chord parameter must lie in [0,1]")
    times = [(1 - s) * a + s * b for a, b in
             zip(cert["start_times"], cert["end_times"])]
    result = partition_prefixes(cert, times, reconstruct_tree=True)
    if not result["valid"]:
        raise ValueError("The spectral chord is outside time-tree space here")
    return result["tree"]


def flag_certificate(t, r):
    cert = common_flag_basis(t, r)
    a, b = cert["start_times"], cert["end_times"]
    points = breakpoints(a, b)
    cert["squared_lower_bound"] = squared_distance(a, b)
    cert["breakpoints"] = points
    for left, right in zip(points, points[1:]):
        s = (left + right) / 2
        test = partition_prefixes(cert, [(1-s)*x+s*y for x, y in zip(a, b)])
        if not test["valid"]:
            cert["attained"] = False
            cert["obstruction"] = {"parameter": s, **test}
            return cert
    cert["attained"] = True
    return cert


def flag_geodesic(t, r, expand=False):
    """JSON-ready compact exact result, or a strict-lower-bound certificate."""
    cert = flag_certificate(t, r)
    out = {"status": "exact" if cert["attained"] else "strict lower bound",
           "vertices": cert["vertices"],
           "basis": [[str(x) for x in row] for row in cert["basis"]],
           "start_times": list(map(str, cert["start_times"])),
           "end_times": list(map(str, cert["end_times"])),
           "relative_permutation": cert["permutation"],
           "squared_lower_bound": str(cert["squared_lower_bound"]),
           "breakpoints": list(map(str, cert["breakpoints"]))}
    if cert["attained"]:
        out["squared_distance"] = out["squared_lower_bound"]
        out["distance"] = "sqrt(squared_distance)"
        if expand:
            out["trees"] = [encode(chord_at(cert, s))
                            for s in cert["breakpoints"]]
    else:
        out["obstruction"] = {
            **cert["obstruction"],
            "parameter": str(cert["obstruction"]["parameter"])}
    return out


if __name__ == "__main__":
    data = json.load(sys.stdin)
    print(json.dumps(flag_geodesic(parse(data[0]), parse(data[1]),
                                  expand="--expand" in sys.argv), indent=2))
