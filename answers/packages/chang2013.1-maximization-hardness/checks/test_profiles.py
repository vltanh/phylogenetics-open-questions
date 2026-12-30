"""Independent tree enumeration for the reductions and the RF table."""
import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import random
import subprocess

from maxrf import Extensions, maximum_rf, minimum_price
from reduce import reduce
from verify import clusters, node_clusters, prune, resolutions, taxa, trees


def subsets(V):
    for k in range(len(V) + 1):
        for A in combinations(V, k):
            yield frozenset(A)


def event(gene, species):
    """Charge parental edges by visiting the paths to the children."""
    paths = {next(iter(C)): p for p, C in node_clusters(species).items() if len(C) == 1}
    D = L = DC = 0

    def visit(g):
        nonlocal D, L, DC
        if type(g) is int:
            return paths[g]
        a, b = map(visit, g)
        i = 0
        while i < min(len(a), len(b)) and a[i] == b[i]:
            i += 1
        copied = i == len(a) or i == len(b)
        D += int(copied)
        for q in [a, b]:
            segment = q[i:]
            DC += len(segment)
            L += len(segment) if copied else len(segment[1:])
        return a[:i]

    visit(gene)
    return D, L, D + L, DC


def aggregate(profile, t, rf=False):
    totals = [0, 0, 0, 0]
    for g, m in Counter(profile).items():
        for i, x in enumerate(event(g, t)):
            totals[i] += m * x
    if rf:
        totals.append(sum(len(clusters(g) ^ clusters(t)) for g in profile))
    return totals


def complement(records):
    rows = [{"taxa": sorted(taxa(g)), "cherry": list(g[0])} for g in records]
    data = reduce({"triplets": rows, "threshold": 0})
    assert len(records) * 2 == data["target_records"]
    result = []
    for r in data["triplets"]:
        u, v = r["cherry"]
        w, = set(r["taxa"]) - {u, v}
        result.append(((u, v), w))
    return rows, result


def minus(profile, t):
    sums = [0] * 5
    for g in profile:
        s = prune(t, taxa(g))
        for i, x in enumerate(aggregate([g], s, True)):
            sums[i] += x
    return sums


def check_triplets():
    for n in range(3, 6):
        X = tuple(range(n))
        for t in trees(X):
            F = [r for q in combinations(X, 3) for r in resolutions(q)]
            for P in ([g] for g in F):
                rows, G = complement(P)
                k = int(clusters(P[0]) == clusters(prune(t, taxa(P[0]))))
                data = reduce({"triplets": rows, "threshold": k})
                scores = minus(G, t)
                assert scores == list(data["minus_thresholds"].values())
                assert aggregate(G, t)[0] == scores[0]
            for g in [((0, 0), 1), (0, (1, 0)), (0, 0)]:
                D, L, DL, DC = event(g, t)
                forks = len(node_clusters(g)) // 2
                assert DC + 2*D == L + 2*forks and DL == D+L
    for row in ({"taxa": [0, 1, 2], "cherry": [0, True]},
                {"taxa": [0, 1, 2], "cherry": [0, 3]},
                {"taxa": [0, 1, 1], "cherry": [0, 1]}):
        try:
            reduce({"triplets": [row]})
        except ValueError:
            continue
        raise AssertionError(row)


def fill(g, X):
    for u in sorted(set(X) - taxa(g), reverse=True):
        g = (g, u)
    return g


def private(V, E):
    def tag(u, v):
        pair = u*u + u + v if v < u else v*v + u
        return 1 + max(V) + pair

    X = tuple(sorted(set(V) | {tag(*e) for e in E}))
    G = [fill((e, tag(*e)), X) for e in E]
    return X, G


def guarded(V, E, z, b):
    X = tuple(V) + (z,)
    n, m = len(X), len(E)
    r = m*(n+b)+1
    G = [fill((e, z), X) for e in E]
    G += [fill((z, u), X) for u in V[:2]] * r
    peak = n*(n+1)//2 - 1
    return X, G, m*(peak + b*(n-3)) + 2*r*(peak + b*(n-2))


def cut(E, A):
    return sum((u in A) != (v in A) for u, v in E)


def first(E, order):
    return sum(1 + min(order.index(u), order.index(v)) for u, v in E)


def caterpillar(t):
    return type(t) is int or (any(type(c) is int for c in t) and all(map(caterpillar, t)))


def check_complete():
    for n in range(2, 5):
        V = tuple(range(n))
        edges = tuple(combinations(V, 2))
        for E in [sorted(A) for A in subsets(edges)] + [[(1, 0), (0, 1), (1, 0)]]:
            m = len(E)
            if E and n + len(set(E)) <= 6:
                X, G = private(V, E)
                assert all(taxa(g) == set(X) and caterpillar(g) for g in G)
                opt = max(cut(E, A) for A in subsets(V))
                scores = []
                for t in trees(X):
                    value = aggregate(G, t)[0] - m*(len(X)-3)
                    assert value <= cut(E, taxa(t[0]))
                    scores.append(value)
                assert max(scores) == opt
            target = min(first(E, order) for order in permutations(V))
            for idx, b in [(3, 0), (1, 2), (2, 3)]:
                X, G, base = guarded(V, E, n, b)
                offset = 2*n*len(G) if b else 0
                assert all(taxa(g) == set(X) and caterpillar(g) for g in G)
                best = 0
                for t in trees(X):
                    utility = aggregate(G, t)[idx] + offset
                    best = max(best, utility)
                    if utility + m*len(X) >= base:
                        assert caterpillar(t) and n in t
                        order = sorted(V, key=lambda u: sum(u in A for A in clusters(t)))
                        assert base - utility == first(E, order)
                assert best + target == base


def check_pairs():
    for n in range(2, 6):
        X = tuple(range(n))
        E = tuple(combinations(X, 2))[::2]
        for t in trees(X):
            D, L, DL, DC = aggregate(E + X, t)
            assert D == 0 and L == DL == DC - 2*len(E)
            assert DC == sum(cut(E, A) for A in clusters(t))
    E = [(0, 1), (0, 2), (1, 2)]
    d = 2*len(E) + 3*len(E) + 1
    T = (fill(0, (0,) + tuple(range(3, 3+d))), (1, 2))
    v = aggregate(E, T)[3]
    assert d*2 <= v < d*3


def check_rf():
    rng = random.Random(2013)
    for n in range(1, 7):
        X = tuple(range(n))
        species = trees(X)
        clades = {t: clusters(t) for t in species}
        profiles = [rng.choices(species, k=rng.randrange(1, 9)) for _ in range(12)]
        if n <= 4:
            profiles.extend(combinations_with_replacement(species, 2))
        for genes in profiles:
            score, t = maximum_rf(genes)
            value = lambda C: sum(len(C ^ clades[g]) for g in genes)
            assert taxa(t) == set(X)
            assert value(clusters(t)) == score == max(map(value, clades.values()))
        for _ in range(8):
            weights = {A: rng.randrange(9) for A in subsets(X) if rng.random() < 0.4}
            value = lambda C: sum(weights.get(A, 0) for A in C if len(A) > 1)
            score, t = minimum_price(X, weights)
            assert value(clusters(t)) == score == min(map(value, clades.values()))
            H = {A for A, w in weights.items() if w}
            paths = Extensions(H)
            B = frozenset(X)
            for A in subsets(X):
                brute = sum(all(A | set(p[:i]) not in H for i in range(1, len(p)))
                            for p in permutations(B - A))
                assert paths.count(A, B) == brute
    X = tuple(range(4))
    score, t = minimum_price(X, {frozenset(A): 1 for A in combinations(X, 3)})
    assert score == 0 and not caterpillar(t)
    for profile in [[], [(1, 2), (1, 3)], [(1, 1)], [(-1, 2)], [(1, 2, 3)]]:
        try:
            maximum_rf(profile)
        except ValueError:
            continue
        raise AssertionError(profile)


def check_lean():
    X = (0, 1, 2, 3)
    V = X[:3]
    a, t = ((0, 1), (2, 3)), (3, (1, (0, 2)))
    E = list(combinations(V, 2))
    P = [a, a, t]
    F = [((0, 1), 2), ((0, 1), 2), ((2, 3), 1)]
    _, G = complement(F)
    Y, genes = private(V, E)
    expected = []

    def report(key, values):
        expected.append(" ".join([key] + list(map(str, values))))

    report("complete", aggregate(P, t, True))
    report("minus", minus(G, t))
    report("rf", [maximum_rf(P)[0], maximum_rf([((0, 1), 2), ((1, 2), 0)])[0]])
    report("dup", [len(Y), aggregate(genes, fill((0, 2), Y))[0]])
    report("pair", [aggregate(E, a)[3], sum(cut(E, A) for A in clusters(a) if len(A) > 1)])
    A, B = frozenset([0]), frozenset(X)
    report("paths", [Extensions(H).count(A, B) for H in (
        [frozenset([0, 1]), frozenset([0, 2, 3])], clusters(a) | clusters(t))])
    for idx, b in [(1, 2), (2, 3), (3, 0)]:
        _, G, base = guarded(V, E, 3, b)
        offset = 6*len(G) if b else 0
        report("guard", [aggregate(G, t)[idx], offset, base, first(E, (1, 0, 2))])
    lean = Path(__file__).resolve().parents[1] / "lean"
    out = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "scripts/RunExamples.lean"],
        text=True, cwd=lean)
    assert out.strip().splitlines() == expected, (expected, out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="compare executable Lean examples")
    args = parser.parse_args()
    check_triplets()
    check_pairs()
    check_complete()
    check_rf()
    if args.lean:
        check_lean()
        print("PASS executable Lean and independent Python scores")
    print("PASS reductions, caterpillar profiles, safe paths and RF witnesses")
