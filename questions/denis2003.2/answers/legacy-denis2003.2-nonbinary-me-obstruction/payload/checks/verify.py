#!/usr/bin/env python3
"""Independent exact checks. No numerical optimizer and no Lean invocation."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from random import Random
import json

PAIRS = list(combinations(range(4), 2))
STAR = [[F(int(i in pair)) for i in range(4)] for pair in PAIRS]
CUTS = [[F((i in side) != (j in side)) for i, j in PAIRS]
        for side in ({0, 1}, {0, 2}, {0, 3})]


def solve(matrix, rhs):
    """Exact Gaussian elimination independent of the manuscript formulas."""
    a = [list(map(F, row)) + [F(y)] for row, y in zip(matrix, rhs)]
    n = len(a)
    for j in range(n):
        k = next(k for k in range(j, n) if a[k][j])
        a[j], a[k] = a[k], a[j]
        q = a[j][j]
        a[j] = [x / q for x in a[j]]
        for k in range(n):
            if k != j:
                q = a[k][j]
                a[k] = [x - q * y for x, y in zip(a[k], a[j])]
    return [row[-1] for row in a]


def wls(design, distances, variances):
    n = len(design[0])
    h = [[sum(row[i] * row[j] / v for row, v in zip(design, variances))
          for j in range(n)] for i in range(n)]
    rhs = [sum(row[i] * d / v for row, d, v in zip(design, distances, variances))
           for i in range(n)]
    return solve(h, rhs)


def predict(design, params):
    return [sum(a * b for a, b in zip(row, params)) for row in design]


def opposite(v):
    return [v[0] + v[5], v[1] + v[4], v[2] + v[3]]


def star_formula(v, d):
    a, b, c = opposite(v)
    t, u, z = opposite(d)
    den = a * b + a * c + b * c
    g = [(c * (t - u) + b * (t - z)) / den,
         (c * (u - t) + a * (u - z)) / den,
         (b * (z - t) + a * (z - u)) / den]
    q = [d[k] - v[k] * g[j] for k, j in enumerate([0, 1, 2, 2, 1, 0])]
    x = (q[0] + q[1] - q[3]) / 2
    return [x, q[0] - x, q[1] - x, q[2] - x]


def binary_score(v, d, split):
    s, t = opposite(v), opposite(d)
    j, k = [i for i in range(3) if i != split]
    return t[split] / 2 + (s[k] * t[j] + s[j] * t[k]) / (2 * (s[j] + s[k]))


def object_vars(weights):
    return [1 / (weights[i] * weights[j]) for i, j in PAIRS]


def gap_numerators(v):
    a, b, c = opposite(v)
    return [a * (b + c) - b * c,
            b * (a + c) - a * c,
            c * (a + b) - a * b]


def family_shift(r):
    den = r * r + 4 * r + 1
    return [(-r * r + 2 * r + 1) / den,
            2 * r / den, 2 * r / den,
            (r * r + 2 * r - 1) / den]


def literal_graft(sizes, r):
    """A literal binary source; candidate contracts its central edge only."""
    edges = []
    leaves = []
    groups = []
    stems = []
    uid = 0

    def node():
        nonlocal uid
        uid += 1
        return ('v', uid)

    def build(taxa):
        if len(taxa) == 1:
            return taxa[0]
        root = node()
        mid = len(taxa) // 2
        for part in (taxa[:mid], taxa[mid:]):
            child = build(part)
            edges.append((root, child))
        return root

    center = ('center', 0)
    for g, n in enumerate(sizes):
        taxa = [('leaf', g, i) for i in range(n)]
        leaves.extend(taxa)
        groups.extend([g] * n)
        root = build(taxa)
        stems.append(len(edges))
        edges.append((center, root))
    n = len(leaves)
    pairs = list(combinations(range(n), 2))
    adj = {}
    for e, (x, y) in enumerate(edges):
        adj.setdefault(x, []).append((y, e))
        adj.setdefault(y, []).append((x, e))
    design = []
    for i, j in pairs:
        q = [(leaves[i], [])]
        seen = {leaves[i]}
        for v, path in q:
            if v == leaves[j]:
                design.append([F(e in path) for e in range(len(edges))])
                break
            for u, e in adj[v]:
                if u not in seen:
                    seen.add(u)
                    q.append((u, path + [e]))
    central = [F((groups[i] in (0, 3)) != (groups[j] in (0, 3))) for i, j in pairs]
    # Adding this central split resolves the center into degree-three vertices.
    distances = [sum(row) + z for row, z in zip(design, central)]
    macro = [F(1), r, r, r * r]
    w = [macro[g] / sizes[g] for g in groups]
    variances = [1 / (w[i] * w[j]) for i, j in pairs]
    actual = wls(design, distances, variances)
    expected = [F(1)] * len(edges)
    for e, shift in zip(stems, family_shift(r)):
        expected[e] += shift
    assert actual == expected
    assert min(actual) > 0
    assert sum(actual) == len(edges) + 8 * r / (r * r + 4 * r + 1)
    assert sum(actual) < len(edges) + 1
    # No other vertex of the candidate is unresolved, independently from scores.
    assert len(adj[center]) == 4
    assert all(len(adj[v]) == 3 for v in adj if v[0] == 'v')
    return n, len(edges)


def verify():
    rng = Random(2003002)
    counts = {'star_projection': 0, 'binary_projection': 0,
              'exact_quartet_classification': 0, 'weight_range': 0,
              'positive_family': 0, 'literal_binary_grafts': 0,
              'robustness_vertices': 0, 'nnls_active_faces': 0,
              'nnls_loss_identity': 0}
    for _ in range(90):
        v = [F(rng.randrange(1, 21), rng.randrange(1, 13)) for _ in range(6)]
        d = [F(rng.randrange(-12, 23), rng.randrange(1, 9)) for _ in range(6)]
        x = wls(STAR, d, v)
        assert x == star_formula(v, d)
        a, b, c = opposite(v)
        t, u, z = opposite(d)
        assert sum(x) == (b * c * t + a * c * u + a * b * z) / (a * b + a * c + b * c)
        counts['star_projection'] += 1
        for s in range(3):
            design = [row + [CUTS[s][i]] for i, row in enumerate(STAR)]
            actual = wls(design, d, v)
            assert sum(actual) == binary_score(v, d, s)
            counts['binary_projection'] += 1
        tips = [F(rng.randrange(1, 10)) for _ in range(4)]
        h = F(rng.randrange(1, 10), 3)
        for true in range(3):
            dt = [z + h * cut for z, cut in zip(predict(STAR, tips), CUTS[true])]
            star_len = sum(star_formula(v, dt))
            truth = sum(tips) + h
            assert (star_len < truth) == (gap_numerators(v)[true] < 0)
            for candidate in range(3):
                actual = binary_score(v, dt, candidate)
                if candidate == true:
                    assert actual == truth
                else:
                    denom = sum(opposite(v)[i] for i in range(3) if i != candidate)
                    assert actual - truth == h * opposite(v)[true] / denom
                    assert actual > truth
            counts['exact_quartet_classification'] += 1
    for weights in combinations_with_replacement(range(1, 21), 4):
        a, b, c, d = map(F, weights)
        gaps = gap_numerators(object_vars([a, b, c, d]))
        A, B, C = a * b + c * d, a * c + b * d, a * d + b * c
        assert all(z >= 0 for z in gaps) == (A * B <= C * (A + B))
        if (a + d) ** 2 <= 16 * a * d:
            assert min(gaps) >= 0
        counts['weight_range'] += 1
    for r in map(F, range(4, 101)):
        b = [F(1)] * 4
        x = [u + y for u, y in zip(b, family_shift(r))]
        v = object_vars([F(1), r, r, r * r])
        d = [u + c for u, c in zip(predict(STAR, b), CUTS[2])]
        assert x == wls(STAR, d, v)
        assert min(x) > 0 and sum(x) < 5
        counts['positive_family'] += 1
    shapes = [(1, 1, 1, k) for k in range(1, 9)] + [(2, 2, 2, 2), (2, 3, 2, 4)]
    for sizes in shapes:
        for r in (F(4), F(5), F(8)):
            literal_graft(sizes, r)
            counts['literal_binary_grafts'] += 1
    # Exact score-order robustness, all vertices of a six-dimensional box.
    from itertools import product
    v = object_vars(list(map(F, (1, 4, 4, 16))))
    d0 = list(map(F, (3, 3, 2, 2, 3, 3)))
    for eps in (F(0), F(1, 10), F(49, 100), F(1, 2)):
        for signs in product((-1, 1), repeat=6):
            d = [x + eps * z for x, z in zip(d0, signs)]
            delta = sum(star_formula(v, d)) - binary_score(v, d, 2)
            expression = (-d[0] - d[1] + 2 * d[2] + 2 * d[3] - d[4] - d[5]) / 132
            assert delta == expression
            assert abs(delta + F(1, 33)) <= 2 * eps / 33
            if eps < F(1, 2):
                assert delta < 0
            counts['robustness_vertices'] += 1
    witness = [F(26, 33), F(41, 33), F(41, 33), F(56, 33)]
    assert star_formula(v, d0) == witness
    assert sum(witness) == F(164, 33)
    # Independent constrained optimization: solve every active face of the
    # nonnegative orthant for each wrong binary topology, then compare losses.
    x0 = witness + [F(0)]
    for wrong in (0, 1):
        design = [row + [CUTS[wrong][i]] for i, row in enumerate(STAR)]
        def qloss(x):
            return sum((a-b)**2 / c for a,b,c in zip(d0,predict(design,x),v))
        face_solutions = []
        for mask in range(32):
            free = [i for i in range(5) if mask >> i & 1]
            xf = [F(0)]*5
            if free:
                values = wls([[row[i] for i in free] for row in design],d0,v)
                for i,t in zip(free,values): xf[i]=t
            if min(xf) >= 0:
                face_solutions.append((qloss(xf),xf))
            counts['nnls_active_faces'] += 1
        best = min(t[0] for t in face_solutions)
        assert best == qloss(x0)
        assert all(x == x0 for q,x in face_solutions if q == best)
        for _ in range(50):
            y = [F(rng.randrange(-10,31),rng.randrange(1,11)) for _ in range(5)]
            difference = [a-b for a,b in zip(predict(design,y),predict(design,x0))]
            rhs = sum(t*t/z for t,z in zip(difference,v)) + F(512,33)*y[4]
            assert qloss(y)-qloss(x0) == rhs
            counts['nnls_loss_identity'] += 1
    print(json.dumps({'status': 'passed', 'counts': counts,
                      'witness_fit': list(map(str, witness)),
                      'witness_total': str(sum(witness)),
                      'true_total': '5', 'lean_executed': False}, indent=2))


if __name__ == '__main__':
    verify()
