"""Check compressed and fallback choices against direct Pauplin length."""

from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations
import random

from greedy import differences, edge_separations, insert, reconstruct, split_edges


def pauplin(tree, distance):
    return sum(distance[i][j] * Q(2, 1 << differences(tree, i)[j])
               for i, j in combinations((v for v in tree if v >= 0), 2))


def direct_choices(distance):
    tree = {-1: [0, 1, 2], 0: [-1], 1: [-1], 2: [-1]}
    result = []
    for taxon in range(3, len(distance)):
        trials = {}
        for e in split_edges(tree):
            new = deepcopy(tree)
            insert(new, e, taxon)
            trials[e] = pauplin(new, distance)
        winner = min(trials, key=trials.__getitem__)
        insert(tree, winner, taxon)
        result.append(winner)
    return result


def cross_law(tree, edge):
    u, v = edge
    du = differences(tree, u)
    dv = differences(tree, v)
    return {
        (i, j): Q(1, 1 << (min(du[i], dv[i]) + min(du[j], dv[j])))
        for i, j in combinations(sorted(k for k in tree if k >= 0), 2)
        if (du[i] < dv[i]) != (du[j] < dv[j])
    }


def exact_tv_checks(tree):
    edges = split_edges(tree)
    laws = {e: cross_law(tree, e) for e in edges}
    pairs = 0
    for e, f in combinations(edges, 2):
        residual = set(laws[e]) | set(laws[f])
        tv = sum(abs(laws[e].get(x, 0) - laws[f].get(x, 0)) for x in residual) / 2
        h = edge_separations(tree, edges, e)[f]
        assert sum(laws[e].values()) == sum(laws[f].values()) == 1
        assert tv == 1 - Q(1, 1 << h)
        saturated = sum(laws[e].get(x, 0) - laws[f].get(x, 0) for x in residual
                        if laws[e].get(x, 0) > laws[f].get(x, 0))
        assert saturated == tv
        pairs += 1
    return pairs


def add_weighted(tree, u, v, length, new, new_length):
    """Split the pendant of v, with a fixed new length for the added leaf."""
    link = min(tree) - 1
    old = tree[u].pop(v)
    tree[v].pop(u)
    assert 0 < length < old and new_length > 0
    tree[u][link] = length
    tree[v][link] = old - length
    tree[link] = {u: length, v: old - length, new: new_length}
    tree[new] = {link: new_length}
    return link


def weighted_from(tree, root):
    distance = {root: Q(0)}
    stack = [root]
    while stack:
        u = stack.pop()
        for v, length in tree[u].items():
            if v not in distance:
                distance[v] = distance[u] + length
                stack.append(v)
    return distance


def side_average(tree, parent, child, distances):
    siblings = [w for w in tree[child] if w != parent]
    if not siblings:
        return distances[child]
    u, v = siblings
    return (side_average(tree, child, u, distances) +
            side_average(tree, child, v, distances)) / 2


def comb_case(radius):
    v, t = -1, 2
    tree = {v: {0: Q(1), 1: Q(1), t: Q(1)},
            0: {v: Q(1)}, 1: {v: Q(1)}, t: {v: Q(1)}}
    parent = v
    for tip in range(3, radius + 4):
        half = tree[parent][t] / 2
        parent = add_weighted(tree, parent, t, half, tip, half)
        assert weighted_from(tree, 0)[tip] == weighted_from(tree, 0)[t]
    c = next(z for z in tree[v] if z < 0)
    before = side_average(tree, v, c, weighted_from(tree, 1))
    x = radius + 4
    half = tree[parent][t] / 2
    add_weighted(tree, parent, t, half, x, 2 * half)
    after = side_average(tree, v, c, weighted_from(tree, 1))
    # The root of the changed side is c. Compute its distance to the old tip.
    plain = {u: list(row) for u, row in tree.items()}
    exponent = differences(plain, c)[t]
    omitted = half / (1 << exponent)
    assert exponent > radius and after - before == omitted
    A_B = weighted_from(tree, 0)[1]

    y = x + 1
    into_C = omitted / 4
    add_weighted(tree, v, c, into_C, y, Q(1))
    d_y = weighted_from(tree, y)
    d_A = d_y[0]
    # The score evaluates the old backbone after x, so collapse the y insertion.
    delta_C = side_average(tree, next(u for u in tree[c] if u not in plain[c]), c, d_y)
    true_diff = (A_B + delta_C - after - d_A) / 4
    cut_diff = (A_B + delta_C - before - d_A) / 4
    assert true_diff == -into_C / 2 and cut_diff == true_diff + omitted / 4
    assert true_diff < 0 < cut_diff

    all_rows = [weighted_from(tree, i) for i in range(y + 1)]
    scale = max(row[j] for row in all_rows for j in range(y + 1))
    D = [[row[j] / scale for j in range(y + 1)] for row in all_rows]
    result = direct_choices(D)
    assert all(edge[1] == t for edge in result[:-1])
    assert result[-1][0] == -1 and result[-1][1] == c
    return true_diff, cut_diff


def main():
    rng = random.Random(20261204)
    exact = fallback = comparisons = 0
    for _ in range(70):
        n = rng.randrange(4, 12)
        features = [tuple(Q(rng.randrange(-4, 5), 3) for _ in range(3)) for _ in range(n)]
        offsets = [15 + sum(t*t for t in f) for f in features]
        factors = (Q(-2),) * 3
        magnitude = rng.choice([0, 0, 1, 40])
        D = [[Q(0)] * n for _ in range(n)]
        for i, j in combinations(range(n), 2):
            residual = Q(rng.randrange(-magnitude, magnitude + 1), 3)
            D[j][i] = D[i][j] = offsets[i] + offsets[j] + residual + sum(
                a*b*c for a, b, c in zip(factors, features[i], features[j], strict=True)
            )
        tree, trace, span = reconstruct(D, features, factors, offsets)
        assert [entry["edge"] for entry in trace] == direct_choices(D)
        if magnitude == 0:
            assert span == 0 and all(x["compressed"] for x in trace)
        exact += sum(x["compressed"] for x in trace)
        fallback += sum(not x["compressed"] for x in trace)
        comparisons += exact_tv_checks(tree)
    for radius in range(1, 11):
        comb_case(radius)
    assert exact and fallback
    print(f"70 greedy inputs, {exact} certified choices, {fallback} exact fallbacks")
    print(f"{comparisons} sharp total-variation comparisons and 10 additive radius failures")


if __name__ == "__main__":
    main()
