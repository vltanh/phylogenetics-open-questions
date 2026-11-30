#!/usr/bin/env python3
"""Independent exact replay against literal permutation enumeration and DFS."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
import json
from math import factorial
from pathlib import Path
import random

from rf_moments import graph_clusters, moments, prepare, raw_rf

RNG = random.Random(201703)
COUNTS = Counter()


def relabel(counter, p):
    # Independent direct map of the elements of every subset.
    ans = Counter()
    for a, m in counter.items():
        moved = sum(1 << p[i] for i in range(len(p)) if a & (1 << i))
        ans[moved] += m
    return ans


def brute(n, a, b):
    values = [raw_rf(a, relabel(b, p)) for p in permutations(range(n))]
    mean = Fraction(sum(values), len(values))
    variance = sum((Fraction(x)-mean)**2 for x in values)/len(values)
    COUNTS["literal_permutations"] += len(values)
    return mean, variance


def check_pair(n, a, b):
    expected = brute(n, a, b)
    got = moments(prepare(n, a), prepare(n, b))
    assert (got["mean"], got["variance"]) == expected, (n, a, b, got, expected)
    assert moments(prepare(n, b), prepare(n, a))["variance"] == got["variance"]
    assert sum(prepare(n, a).pairs.values()) == sum(a.values())**2
    COUNTS["multiset_pairs"] += 1


def dfs_clusters(taxa, graph):
    """Independent literal reachability; does not use topological dynamic programming."""
    edges = [(str(u), str(v)) for u, v in graph["edges"]]
    leaves = {str(v): label for v, label in graph["leaves"].items()}
    vertices = set(leaves) | {x for edge in edges for x in edge}
    ans = Counter()
    for source in vertices:
        seen, stack = set(), [source]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            stack.extend(w for u, w in edges if u == v)
        mask = sum(1 << i for i, taxon in enumerate(taxa)
                   if next(v for v, label in leaves.items() if label == taxon) in seen)
        ans[mask] += 1
    return ans


def random_graph(n, insertions):
    # Start from a literal binary tree, then insert reticulation arcs by subdivision.
    leaves = {str(i): f"t{i}" for i in range(n)}
    parts = list(leaves)
    edges = []
    nxt = n
    while len(parts) > 1:
        i, j = RNG.sample(range(len(parts)), 2)
        a, b = parts[i], parts[j]
        parent = str(nxt)
        nxt += 1
        edges.extend([(parent, a), (parent, b)])
        parts = [p for k, p in enumerate(parts) if k not in (i, j)] + [parent]
    taxa = [f"t{i}" for i in range(n)]
    for _ in range(insertions):
        for attempt in range(20):
            if len(edges) < 2:
                break
            i, j = RNG.sample(range(len(edges)), 2)
            u, v = edges[i]
            x, y = edges[j]
            s, h = str(nxt), str(nxt+1)
            candidate = [edge for k, edge in enumerate(edges) if k not in (i, j)]
            candidate += [(u,s),(s,v),(x,h),(h,y),(s,h)]
            try:
                graph_clusters(taxa, {"edges":candidate,"leaves":leaves})
            except ValueError:
                continue
            edges, nxt = candidate, nxt+2
            break
    return taxa, {"edges":edges,"leaves":leaves}


def main():
    # Every pair of multisets on at most two taxa, with multiplicities 0,1,2.
    for n in range(3):
        multisets = [Counter({a:m for a,m in enumerate(ms) if m})
                     for ms in product(range(3), repeat=1 << n)]
        for a in multisets:
            for b in multisets:
                check_pair(n,a,b)

    # Nonlaminar sets, empty/full clusters, unequal multiplicities, all permutations.
    for n, count in [(3,100),(4,80),(5,45),(6,15),(7,3)]:
        for _ in range(count):
            a = Counter({RNG.randrange(1 << n):RNG.randrange(1,5) for _ in range(9)})
            b = Counter({RNG.randrange(1 << n):RNG.randrange(1,5) for _ in range(11)})
            check_pair(n,a,b)

    # Literal binary rooted DAGs with unbounded-level allowance.
    for n, count in [(3,12),(4,12),(5,8),(6,3)]:
        for _ in range(count):
            taxa, g = random_graph(n,RNG.randrange(3))
            _, h = random_graph(n,RNG.randrange(3))
            a, b = graph_clusters(taxa,g), graph_clusters(taxa,h)
            assert a == dfs_clusters(taxa,g)
            assert b == dfs_clusters(taxa,h)
            check_pair(n,a,b)
            # Recompute reachability after a literal leaf-label permutation.
            p = list(range(n))
            RNG.shuffle(p)
            hp = {"edges":h["edges"], "leaves":{v:taxa[p[taxa.index(x)]] for v,x in h["leaves"].items()}}
            assert dfs_clusters(taxa,hp) == relabel(b,p)
            COUNTS["literal_network_pairs"] += 1

    triangle = json.loads((Path(__file__).parent/"triangle.json").read_text())
    a,b = [graph_clusters(triangle["taxa"],g) for g in triangle["networks"]]
    check_pair(3,a,b)
    m = moments(prepare(3,a),prepare(3,b))
    assert (m["mean"],m["variance"]) == (Fraction(8,3),Fraction(32,9))
    da,db = Counter({x:1 for x in a}),Counter({x:1 for x in b})
    md = moments(prepare(3,da),prepare(3,db))
    assert (md["mean"],md["variance"]) == (Fraction(4,3),Fraction(8,9))
    # Same singleton size histogram, different pair profile: variance needs overlaps.
    A=Counter({3:1,12:1})
    B=Counter({3:1,5:1})
    assert prepare(4,A).single == prepare(4,B).single
    ma=moments(prepare(4,A),prepare(4,A))
    mb=moments(prepare(4,A),prepare(4,B))
    assert ma["mean"] == mb["mean"] and ma["variance"] != mb["variance"]
    COUNTS["same_marginal_obstructions"] += 1

    # Rejection of malformed graph inputs, so cycles cannot silently produce counts.
    for bad in [
        {"edges":[["r","a"],["r","a"]],"leaves":{"a":"t0"}},
        {"edges":[["r","s"],["s","r"],["s","a"]],"leaves":{"a":"t0"}},
        {"edges":[["r","a"],["s","b"]],"leaves":{"a":"t0","b":"t1"}},
    ]:
        try:
            graph_clusters(list(bad["leaves"].values()),bad)
            raise AssertionError("Malformed graph accepted")
        except ValueError:
            COUNTS["malformed_inputs_rejected"] += 1
    print(json.dumps({"status":"PASS", **COUNTS,
        "triangle_mean":str(m["mean"]),"triangle_variance":str(m["variance"]),
        "same_marginal_variances":[str(ma["variance"]),str(mb["variance"])]},indent=2))


if __name__ == "__main__":
    main()
