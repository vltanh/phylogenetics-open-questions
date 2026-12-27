"""Check local switching, pooled triple projection and exact Bayesian recovery."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb

from examples import run as run_reconstruction_checks
from reconstruct import nested


def descendants(arcs, start):
    reached = {start}
    while True:
        enlarged = reached | {v for u, v in arcs if u in reached}
        if enlarged == reached:
            return reached
        reached = enlarged


def get_blobs(arcs, reticulations):
    undirected = arcs | {(v, u) for u, v in arcs}
    nonbridges = set()
    for u, v in arcs:
        if v in descendants(undirected - {(u, v), (v, u)}, u):
            nonbridges.update(((u, v), (v, u)))
    return {frozenset(descendants(nonbridges, v) & reticulations)
            for v in reticulations}


def switched_clusters(arcs, leaves, state):
    switched = {(u, v) for u, v in arcs if v not in state or state[v] == u}
    vertices = {u for arc in arcs for u in arc}
    return frozenset(frozenset(descendants(switched, u) & leaves) for u in vertices
                     if 0 < len(descendants(switched, u) & leaves) < len(leaves))


def projection(clusters, leaf_subset):
    return frozenset(c & leaf_subset for c in clusters if 0 < len(c & leaf_subset)
                     < len(leaf_subset))


def gall(prefix, bit=False):
    root, p, q, h, a, b, c = [f"{prefix}{x}" for x in "upqhabc"]
    q_leaf, h_leaf = (c, b) if bit else (b, c)
    arcs = {(root, p), (root, q), (p, h), (q, h), (p, a), (q, q_leaf), (h, h_leaf)}
    return arcs, {a, b, c}


def test_families():
    left, leaves_left = gall("L")
    right, leaves_right = gall("R", True)
    yield left, leaves_left, [1]
    yield left | right | {("root", "Lu"), ("root", "Ru")}, leaves_left | leaves_right, [1, 1]
    yield (left - {("Lh", "Lc")}) | right | {("Lh", "Ru")}, \
        (leaves_left - {"Lc"}) | leaves_right, [1, 1]
    yield (left - {("Lp", "Lh")}) | {("Lp", "w"), ("w", "Ld"), ("w", "Lh")}, \
        leaves_left | {"Ld"}, [1]
    yield {
        ("u", "p"), ("u", "q"), ("p", "p0"), ("p", "p1"),
        ("q", "q0"), ("q", "q1"), ("p0", "a"), ("p1", "b"),
        ("q0", "c"), ("q1", "d"), ("p0", "r0"), ("q0", "r0"),
        ("p1", "r1"), ("q1", "r1"), ("r0", "e"), ("r1", "f"),
    }, set("abcdef"), [2]
    yield {("u", "p"), ("u", "q"), ("p", "a"), ("p", "b"), ("q", "c"),
           ("q", "d")}, set("abcd"), []


def determine_test(arcs, leaves, blob_sizes):
    vertices = {u for arc in arcs for u in arc}
    parents = {v: sorted(u for u, child in arcs if child == v) for v in vertices}
    retics = {v for v in vertices if len(parents[v]) == 2}
    assert len([v for v in vertices if not parents[v]]) == 1
    for u in vertices:
        edges_out = {v for v in vertices if (u, v) in arcs}
        if edges_out:
            assert len(edges_out) == (1 if u in retics else 2)
            assert any(len(parents[v]) == 1 for v in edges_out)
        else:
            assert u in leaves
        for v in edges_out:
            assert v not in descendants(arcs - {(u, v)}, u)
    blobs = sorted(map(sorted, get_blobs(arcs, retics)))
    assert sorted(map(len, blobs)) == blob_sizes
    rows = []
    for choices in product(*(parents[v] for v in sorted(retics))):
        state = dict(zip(sorted(retics), choices))
        key = tuple(tuple(state[v] for v in blob) for blob in blobs)
        rows.append((key, switched_clusters(arcs, leaves, state)))

    def has_witness(predicate):
        successes = [k for k, clusters in rows if predicate(clusters)]
        return any(
            all(predicate(clusters) for k, clusters in rows if k[i] == key[i])
            for key in successes for i in range(len(blobs))
        ) or len(successes) == len(rows)

    full = frozenset(leaves)
    wired = {u: frozenset(descendants(arcs, u) & leaves) for u in vertices}
    for u, v in arcs:
        pair = (wired[u], wired[v])
        assert has_witness(lambda cs: pair in nested(full, cs))
    assert len(retics) <= len(leaves) - 1
    assert len(vertices) == 2 * (len(leaves) + len(retics)) - 1
    baseline = rows[0][0]
    local_support = frozenset.union(*(c for k, c in rows
                                     if sum(a != b for a, b in zip(k, baseline)) <= 1))
    complete = frozenset.union(*(c for _, c in rows))
    assert complete == local_support
    assert all(has_witness(lambda cs: c in cs) for c in complete)
    assert len(complete) <= len(vertices) * 2 ** max(blob_sizes, default=0)
    tested_patterns = 0
    for size in range(2, len(leaves) + 1):
        for subset in combinations(sorted(leaves), size):
            group = frozenset(subset)
            restricted = {projection(c, group) for _, c in rows}
            assert len(restricted) <= 2 ** (max(blob_sizes, default=0) * ((size - 1) // 2))
            if size <= 4:
                assert all(has_witness(lambda cs: projection(cs, group) == tree)
                           for tree in restricted)
                assert restricted == {projection(c, group) for k, c in rows
                                      if sum(a != b for a, b in zip(k, baseline)) <= 1}
                tested_patterns += len(restricted)
            if size == 3:
                assert projection(complete, group) == frozenset.union(*restricted)
                for pair in combinations(subset, 2):
                    pair = frozenset(pair)
                    assert any(pair in s for s in restricted) == any(
                        c & group == pair for c in complete
                    )
    return tested_patterns


def check_gall_bits():
    for bit in (False, True):
        arcs, leaves = gall("L", bit)
        common = switched_clusters(arcs, leaves, {"Lh": "Lq"})
        rare = switched_clusters(arcs, leaves, {"Lh": "Lp"})
        assert frozenset({"Lb", "Lc"}) in common
        assert frozenset({"La", "Lb" if bit else "Lc"}) in rare


def check_exact_lower(g, m, eta):
    masses = defaultdict(lambda: defaultdict(Fraction))
    for bits in product((0, 1), repeat=g):
        for flags in product((0, 1), repeat=g * m):
            observations = tuple(bits[i % g] if flag else None
                                 for i, flag in enumerate(flags))
            rare = sum(flags)
            mass = eta ** rare * (1 - eta) ** (g * m - rare) / 2 ** g
            masses[observations][bits] += mass
    assert sum(sum(by_bit.values()) for by_bit in masses.values()) == 1
    optimal_success = sum(max(by_bit.values()) for by_bit in masses.values())
    assert optimal_success == (1 - (1 - eta) ** m / 2) ** g
    p = (1 - eta) ** m
    assert optimal_success == sum(comb(g, u) * p ** u * (1 - p) ** (g - u) / 2 ** u
                                  for u in range(g + 1))


def check_count_threshold():
    for m in range(8):
        for original in product((0, 1), repeat=m):
            for observed in product((0, 1), repeat=m):
                changes = sum(a != b for a, b in zip(original, observed))
                for b in range(changes, m + 1):
                    if sum(original) == 0:
                        assert sum(observed) <= b
                    if sum(original) > 2 * b:
                        assert sum(observed) > b


def check_corruption():
    """Couple neighbouring family members using full switched trees as rows."""
    g = 2
    eta = Fraction(1, 5)
    words = list(product((0, 1), repeat=g))
    row = {}
    for r in words:
        left, a = gall("L", r[0])
        right, b = gall("R", r[1])
        edges = left | right | {("root", "Lu"), ("root", "Ru")}
        for flags in words:
            state = {side+"h": side+("p" if flag else "q")
                     for side, flag in zip("LR", flags)}
            row[r, flags] = switched_clusters(edges, a | b, state)
    possible = set(row.values())

    def distance(x, y):
        return sum(l != r for l, r in zip(x, y))

    for m in range(5):
        for budget in range(m+1):
            p = sum(comb(m, k)*eta**k*(1-eta)**(m-k)
                    for k in range(min(2*budget, m)+1))
            failure = Fraction(0)
            for matrix in product(words, repeat=m):
                sparse = [j for j in range(g) if sum(t[j] for t in matrix) <= 2*budget]
                if not sparse:
                    continue
                j = sparse[0]
                hits = sum(map(sum, matrix))
                failure += eta**hits*(1-eta)**(m*g-hits)
                for r in words:
                    s = tuple(v ^ (i == j) for i, v in enumerate(r))
                    x = tuple(row[r, t] for t in matrix)
                    y = tuple(row[s, t] for t in matrix)
                    diff = [i for i in range(m) if x[i] != y[i]]
                    assert len(diff) == sum(t[j] for t in matrix) <= 2*budget
                    mid = tuple(y[i] if i in diff[:budget] else x[i] for i in range(m))
                    assert set(mid) <= possible
                    assert max(distance(x, mid), distance(y, mid)) <= budget
            assert failure == 1-(1-p)**g
            assert min(1, g*p)/4 <= failure/2
    for m in range(9):
        rate = [eta if i % 2 else 2*eta for i in range(m)]
        for budget in range(m+1):
            exact = Fraction(0)
            for a in product((0, 1), repeat=m):
                if sum(a) <= 2*budget:
                    probability = Fraction(1)
                    for bit, w in zip(a, rate):
                        probability *= w if bit else 1-w
                    exact += probability
            assert exact <= sum(comb(m, k)*eta**k*(1-eta)**(m-k)
                                for k in range(min(2*budget, m)+1))


def main():
    families = list(test_families())
    patterns = sum(determine_test(*case) for case in families)
    check_gall_bits()
    for g in range(1, 4):
        for m in range(4):
            for eta in (Fraction(1, 5), Fraction(1, 2)):
                check_exact_lower(g, m, eta)
    check_count_threshold()
    check_corruption()
    run_reconstruction_checks()
    assert patterns > 0
    print("Verified local patterns, exact Bayes bounds, thresholds and sparse-column attacks.")


if __name__ == "__main__":
    main()
