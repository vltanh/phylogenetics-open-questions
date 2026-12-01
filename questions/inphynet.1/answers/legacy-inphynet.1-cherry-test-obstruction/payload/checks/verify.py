#!/usr/bin/env python3
"""Independent exact checks. Python standard library only; no Lean invocation.

The graph enumerator, path-distance routine, and all-ties NJ implementation are
independent of the split-coordinate representation used in the Lean draft.
"""
from fractions import Fraction as F
from itertools import combinations, product
import json


def canon(side, n):
    side = frozenset(side)
    return frozenset(range(n)) - side if 0 in side else side


def adjacent(edges):
    a = {}
    for x, y, w in edges:
        a.setdefault(x, []).append((y, F(w)))
        a.setdefault(y, []).append((x, F(w)))
    return a


def distances(edges, n):
    a = adjacent(edges)
    d = {}
    for x in range(n):
        todo = [(x, None, F(0))]
        while todo:
            y, parent, length = todo.pop()
            if y >= 0:
                d[x, y] = length
            todo.extend((z, y, length + w) for z, w in a[y] if z != parent)
    return d


def graph_cherries(edges, n):
    a = adjacent(edges)
    return {frozenset((i, j)) for i, j in combinations(range(n), 2)
            if a[i][0][0] == a[j][0][0]}


def graph_splits(edges, n):
    a = adjacent(edges)
    result = set()
    for x, y, _ in edges:
        seen, todo = {y}, [x]
        while todo:
            z = todo.pop()
            if z in seen:
                continue
            seen.add(z)
            todo.extend(v for v, _ in a[z] if v not in seen)
        side = {v for v in seen if 0 <= v < n and v != y}
        if y >= 0:
            side.discard(y)
        if 2 <= len(side) <= n - 2:
            result.add(canon(side, n))
    return frozenset(result)


def binary_trees(n):
    trees = [[(-1, 0, 1), (-1, 1, 1), (-1, 2, 1)]]
    for leaf in range(3, n):
        new = []
        for edges in trees:
            for j, (x, y, _) in enumerate(edges):
                vertex = 1 - leaf
                new.append(edges[:j] + edges[j + 1:] +
                           [(x, vertex, 1), (vertex, y, 1), (vertex, leaf, 1)])
        trees = new
    return trees


def contrasts(d, a, b, x, y):
    return (d[a, b] + d[x, y] - d[a, x] - d[b, y],
            d[a, b] + d[x, y] - d[a, y] - d[b, x])


def original_tests(d, cherries, n):
    return all(max(contrasts(d, *sorted(c), x, y)) < 0
               for c in cherries for x, y in combinations(set(range(n)) - c, 2))


def quartet_topology(d, leaves):
    a, b, c, e = leaves
    sums = (d[a, b] + d[c, e], d[a, c] + d[b, e], d[a, e] + d[b, c])
    lo = min(sums)
    return tuple(i for i, value in enumerate(sums) if value == lo)


def q_scores(d, active):
    rows = {i: sum(d[i, j] for j in active) for i in active}
    return {(i, j): (len(active) - 2) * d[i, j] - rows[i] - rows[j]
            for i, j in combinations(sorted(active), 2)}


def nj_all(d, n, active=None, clusters=None, formed=frozenset(), trace=()):
    """All exact tied choices, using the Studier--Keppler/NJ update."""
    if active is None:
        active = frozenset(range(n))
        clusters = {i: frozenset((i,)) for i in active}
    if len(active) <= 3:
        return [(formed, trace)]
    scores = q_scores(d, active)
    minimum = min(scores.values())
    outputs = []
    for (i, j), value in scores.items():
        if value != minimum:
            continue
        k = max(clusters) + 1
        rest = active - {i, j}
        reduced = {(a, b): d[a, b] for a in rest for b in rest}
        reduced[k, k] = F(0)
        for a in rest:
            reduced[k, a] = reduced[a, k] = (d[i, a] + d[j, a] - d[i, j]) / 2
        cluster = clusters[i] | clusters[j]
        split = canon(cluster, n)
        updated = formed | {split} if 2 <= len(split) <= n - 2 else formed
        outputs.extend(nj_all(reduced, n, rest | {k}, {**clusters, k: cluster},
                              updated, trace + ((i, j, value),)))
    return outputs


def balanced_graph(alpha=1, beta=2, gamma=1, pendant=None):
    pendant = pendant or [1] * 6
    return [(-4, -1, alpha), (-4, -2, beta), (-4, -3, gamma)] + [
        (-(i // 2 + 1), i, pendant[i]) for i in range(6)]


def target_graph():
    return [(-1, 0, 1), (-1, 1, 1), (-1, -2, 1), (-2, 2, 1),
            (-2, -3, 1), (-3, 3, 1), (-3, -4, 1), (-4, 4, 1), (-4, 5, 1)]


PAIRS = tuple(combinations(range(6), 2))


def linear_coefficients(function):
    """Recover a linear form exactly by evaluating the 15 standard basis maps."""
    out = []
    for a, b in PAIRS:
        d = {(i, j): F(int({i, j} == {a, b})) if i != j else F(0)
             for i in range(6) for j in range(6)}
        out.append(function(d))
    return tuple(out)


def certificate_forms():
    forms = []
    for a, b in PAIRS:
        forms.append((f"positive_{a}{b}", lambda d, a=a, b=b: d[a, b]))
    for a, b, c in combinations(range(6), 3):
        for x, y, z in ((a, b, c), (a, c, b), (b, c, a)):
            forms.append((f"triangle_{x}{y}_{z}",
                          lambda d, x=x, y=y, z=z: d[x, z] + d[z, y] - d[x, y]))
    for a, b in ((0, 1), (4, 5)):
        for x, y in combinations(set(range(6)) - {a, b}, 2):
            for k in (0, 1):
                forms.append((f"original_{a}{b}_{x}{y}_{k}",
                              lambda d, a=a, b=b, x=x, y=y, k=k:
                              -contrasts(d, a, b, x, y)[k]))
    for i, j in PAIRS:
        if (i, j) != (2, 3):
            forms.append((f"score_{i}{j}", lambda d, i=i, j=j:
                          q_scores(d, range(6))[i, j] - q_scores(d, range(6))[2, 3]))
    return forms


def main():
    n_pairs = 0
    trees_checked = 0
    for n in range(4, 7):
        trees = binary_trees(n)
        expected = {4: 3, 5: 15, 6: 105}[n]
        assert len(trees) == expected
        codes = [graph_splits(e, n) for e in trees]
        assert len(set(codes)) == expected
        metrics = [distances(e, n) for e in trees]
        cherries = [graph_cherries(e, n) for e in trees]
        quartets = list(combinations(range(n), 4))
        profiles = [tuple(quartet_topology(d, q) for q in quartets) for d in metrics]
        for ti, tc in enumerate(cherries):
            for ui, d in enumerate(metrics):
                assert original_tests(d, tc, n) == (tc <= cherries[ui])
                assert (profiles[ti] == profiles[ui]) == (codes[ti] == codes[ui])
                n_pairs += 1
        trees_checked += expected

    d = distances(balanced_graph(), 6)
    target = target_graph()
    assert graph_cherries(target, 6) == {frozenset((0, 1)), frozenset((4, 5))}
    assert original_tests(d, graph_cherries(target, 6), 6)
    scores = q_scores(d, range(6))
    assert scores[2, 3] == -36
    assert scores[0, 1] == scores[4, 5] == -32
    assert min(v for p, v in scores.items() if p != (2, 3)) == -32
    runs = nj_all(d, 6)
    assert len(runs) == 4
    assert {code for code, _ in runs} == {graph_splits(balanced_graph(), 6)}
    assert graph_splits(target, 6) not in {code for code, _ in runs}

    forms = certificate_forms()
    radii = []
    for name, function in forms:
        coeff = linear_coefficients(function)
        assert function(d) == sum(c * d[p] for c, p in zip(coeff, PAIRS))
        assert function(d) > 0
        radii.append((function(d) / sum(abs(c) for c in coeff), name))
    assert len(forms) == 113
    assert min(r for r, _ in radii) == F(1, 3)
    attaining = [name for r, name in radii if r == F(1, 3)]
    assert attaining == ["score_01", "score_45"]

    boundary = dict(d)
    for a, b in PAIRS:
        sign = (-1 if (a, b) == (0, 1) else
                1 if (a, b) == (2, 3) else
                1 if a in (0, 1) and b in (4, 5) else
                -1 if a in (2, 3) and b in (4, 5) else 0)
        boundary[a, b] = boundary[b, a] = d[a, b] + F(sign, 3)
    bs = q_scores(boundary, range(6))
    assert max(abs(boundary[p] - d[p]) for p in PAIRS) == F(1, 3)
    assert bs[0, 1] == bs[2, 3] == min(bs.values())
    assert all(f(boundary) > 0 for name, f in forms if not name.startswith("score_"))

    family_cases = 0
    for a, b, c in product((F(1, 3), F(1), F(2), F(7, 2)), repeat=3):
        p = [F(i + 1, 3) for i in range(6)]
        fd = distances(balanced_graph(a, b, c, p), 6)
        qs = q_scores(fd, range(6))
        common = -2 * sum(p) - 4 * (a + b + c)
        assert qs[0, 1] == common - 4 * a
        assert qs[2, 3] == common - 4 * b
        assert qs[4, 5] == common - 4 * c
        winners = {pair for pair, q in qs.items() if q == min(qs.values())}
        assert winners == {pair for pair, w in zip(((0, 1), (2, 3), (4, 5)), (a, b, c))
                           if w == max(a, b, c)}
        assert {code for code, _ in nj_all(fd, 6)} == {graph_splits(balanced_graph(), 6)}
        family_cases += 1

    print(json.dumps({"status": "passed", "literal_binary_trees": trees_checked,
                      "exhaustive_ordered_tree_pairs": n_pairs,
                      "complete_NJ_tie_traces": len(runs),
                      "strict_linear_certificate_forms": len(forms),
                      "sharp_radius": "1/3", "positive_family_instances": family_cases,
                      "tree_metric_source": "independent weighted graph paths",
                      "Lean_compiled": False}, indent=2))


if __name__ == "__main__":
    main()
