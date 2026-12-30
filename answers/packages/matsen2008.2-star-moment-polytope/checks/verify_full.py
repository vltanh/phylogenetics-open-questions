#!/usr/bin/env python3
"""Exact checks for the full CFN model, facet enumeration and graph witnesses."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import gcd, prod
from pathlib import Path

from full_star import Star, transform, upper


def even_subsets(n):
    return [sum(1 << i for i in s)
            for k in range(0, n + 1, 2) for s in combinations(range(n), k)]


def endpoint(n, s):
    return tuple(int(a.bit_count() % 2 == 0 and a & s == a) for a in range(1 << n))


def product(x, y):
    return sum(u * v for u, v in zip(x, y, strict=True))


def rank(matrix):
    """Fraction-free elimination over the integers."""
    rows = [list(row) for row in matrix]
    at = 0
    for i in range(len(rows[0]) if rows else 0):
        pivot = next((j for j in range(at, len(rows)) if rows[j][i]), None)
        if pivot is None:
            continue
        rows[at], rows[pivot] = rows[pivot], rows[at]
        r = rows[at]
        for j in range(at + 1, len(rows)):
            s = rows[j]
            if s[i]:
                v = [r[i] * x - s[i] * y for x, y in zip(s, r, strict=True)]
                d = gcd(*v)
                rows[j] = [x // d for x in v] if d else v
        at += 1
    return at


def all_pairs(n, order):
    """Normalized rational pairs followed by direct support minimization."""
    I = range(1 << n)
    rows = {tuple(Q(i == j) for i in I) for j in I}
    for a in order:
        h = {r: sum((-1)**(i.bit_count() + 1) * r[i] for i in I if i & a == i)
             for r in rows}
        candidates = {r for r in rows if h[r] == 0}
        for p in (r for r in rows if h[r] > 0):
            for q in (r for r in rows if h[r] < 0):
                candidates.add(tuple((h[p] * q[i] - h[q] * p[i]) / (h[p] - h[q]) for i in I))
        supports = {r: frozenset(i for i in I if r[i]) for r in candidates}
        rows = {r for r in candidates if not any(s < supports[r] for s in supports.values())}
    return rows


def quintet_orbits(facets):
    coords = even_subsets(5)
    table = Path(__file__).with_name("quintet_orbits.tsv").read_text().splitlines()
    tex = (Path(__file__).resolve().parents[1] / "docs/paper.tex").read_text()
    tabular = tex.split(r"\begin{tabular}", 1)[1].split(r"\end{tabular}", 1)[0]
    header, numbers = tabular.split(r"\toprule", 1)[1].split(r"\midrule", 1)
    header = header.replace("$", "").replace("\\\\", "").replace("&", " ").split()
    assert header == ["Size", "1"] + table[0].split()[2:]
    lines = numbers.split(r"\bottomrule", 1)[0].strip().splitlines()
    assert [row.replace("$", "").replace("\\\\", "").replace("&", " ").split()
            for row in lines] == [row.split() for row in table[1:]]
    assert table[0].split() == ["orbit", "empty"] + [
        "".join(str(i + 1) for i in range(5) if s >> i & 1) for s in coords[1:]]
    reconstructed = set()
    for row in table[1:]:
        size, *entries = map(int, row.split())
        c = dict(zip(coords, entries, strict=True))
        orbit = {tuple(c[sum(1 << p[i] for i in range(5) if a >> i & 1)] for a in coords)
                 for p in permutations(range(5))}
        assert len(orbit) == size and orbit.isdisjoint(reconstructed)
        reconstructed.update(orbit)
    assert reconstructed == {tuple(c[a] for a in coords) for c in facets}


def rebuild(n, answer):
    assert answer["member"]
    w = {int(s): Q(v) for s, v in answer["weights"].items()}
    assert min(w.values()) > 0 and sum(w.values()) == 1
    E = {s: endpoint(n, s) for s in w}
    return [sum(weight * E[s][a] for s, weight in w.items()) for a in range(1 << n)]


def check_facets(n):
    model = Star(n)
    facets = model.facets()
    I = range(1 << n)
    order = sorted((a for a in I if a.bit_count() % 2), key=int.bit_count)
    assert {tuple(Q(x, sum(r)) for x in r) for r in model.rows} == all_pairs(n, order)
    assert Star(n, reversed(order)).facets() == facets
    assert len(set(facets)) == len(facets)
    e = [endpoint(n, s) for s in I]
    d = len(even_subsets(n))
    assert rank(e) == d
    for c in facets:
        assert gcd(*c) == 1 and all(c[i] == 0 for i in order)
        p = tuple(product(c, x) for x in e)
        tight = [x for x, v in zip(e, p, strict=True) if not v]
        assert min(p) >= 0 and max(p) > 0 and rank(tight) == d - 1
        assert p in model.rows
        if not tight:
            continue
        # Signed endpoint weights lower every slack from a relative interior
        # point of this facet. Integral slacks bound a sufficient step size.
        step = 1 + max(map(sum, model.rows)) + len(e)
        z = [int(x == 0) * step - 1 for x in p]
        q = [Q(product(z, col), sum(z)) for col in zip(*e)]
        assert [r for r in facets if product(r, q) < 0] == [c]
        answer = model.test(q)
        assert not answer["member"] and answer["normal"] == c
        assert Q(answer["residual"]) == product(c, q) < 0
    if n == 5:
        quintet_orbits(facets)
    for s in I:
        assert rebuild(n, model.test(e[s])) == list(e[s])
    theta = [Q(i + 1, n + 2) for i in range(n)]
    table = [sum(prod(((1 + b * (-1)**(z >> i & 1) * t) / 2
                       for i, t in enumerate(theta)), start=Q(1)) for b in (-1, 1)) / 2 for z in I]
    q = transform(table)
    assert q == [prod((t for i, t in enumerate(theta) if a >> i & 1), start=Q(1))
                 if a.bit_count() % 2 == 0 else 0 for a in I]
    assert rebuild(n, model.test(q)) == q
    assert not model.test([Q(0)] * len(e))["member"]
    if n:
        assert not model.test(transform([1] + [0] * (len(e) - 1)))["member"]


def check_graphs(k, m):
    n = 2*k + m
    I = range(1 << n)
    match = {3 << (2*i) for i in range(k)}
    profiles = {}
    graphs = {}
    positive = 0
    for bits in range(1 << (k*m)):
        spokes = {(1 << (2*i + (bits >> (i*m+j) & 1))) | (1 << (2*k+j))
                  for i in range(k) for j in range(m)}
        edges = match | spokes
        assert len(edges) == k * (m + 1)
        assert not any(sum((a & s == a) for a in edges) >= 3 for s in I if s.bit_count() == 3)
        q = [Q(1)] + [Q(a in edges, len(edges) - 1) for a in range(1, len(I))]
        assert sum(q[a] for a in edges) > 1
        table = [Q(sum(1 + (-1)**((a & z).bit_count()) for a in edges) - 1,
                   len(I) * (len(edges) - 1)) for z in I]
        assert transform(table) == q and sum(table) == 1
        positive += min(table) > 0
        profiles[bits] = q
        graphs[bits] = edges
    assert positive == (1 << (k*m)) - (1 << (k+m-1))
    for first, second in combinations(profiles, 2):
        u, v = profiles[first], profiles[second]
        edges = graphs[first] | graphs[second]
        tri = next(s for s in I if s.bit_count() == 3 and sum(a & s == a for a in edges) == 3)
        w = [int(a in graphs[first]) + int(a in graphs[second]) -
             int(a in edges and a & tri == a) + int(a == tri) for a in I]
        assert min(w) >= 0 and sum(w) == 2 * (len(graphs[first]) - 1)
        z = upper(w)
        assert [(x + y) / 2 for x, y in zip(u, v)] == [
            0 if a.bit_count() % 2 else Q(z[a], sum(w)) for a in I]


def check_exponent():
    for n in range(3, 129):
        k = (n + 2) // 4
        m = n - 2*k
        d = n*n // 8
        assert k > 0 and m > 0 and k*m == d
        assert d == max(i*j for i in range(1, n) for j in range(1, n - 2*i + 1))
        if n >= 6:
            assert 2**d - 2**(k+m-1) >= 2**(d-1)


def run():
    for n in range(6):
        check_facets(n)
    check_graphs(2, 1)
    check_graphs(2, 2)
    check_graphs(2, 3)
    check_exponent()


if __name__ == "__main__":
    run()
    print("Passed exact full star checks.")
