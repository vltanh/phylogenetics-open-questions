#!/usr/bin/env python3
"""Independent exact comparison of cubic Hasse reconstruction and the scan.

Taxon sets are integer masks.  The mathematical algorithm uses length-n
bitstrings; Python integers are a convenient exact checker representation.
"""
from itertools import combinations, product
from pathlib import Path
import argparse, json, random, sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'implementation'))
from reconstruct import reconstruct


def sub(a, b): return a & ~b == 0
def lt(p, q):
    s, h = p; t, k = q
    return p != q and (sub(s | h, t) or sub(s | h, k)
        or (s != t and sub(s, t) and h == k and h != 0))


def compatible(pairs, n):
    a = set(pairs); full = (1 << n)-1
    if (full, 0) not in a or any((1 << i, 0) not in a for i in range(n)):
        return False
    if any(not s or s & h or (s | h) & ~full for s, h in a): return False
    if any(h and (h, 0) not in a for s, h in a): return False
    for p, q in combinations(a, 2):
        s, h = p; t, k = q
        cases = [lt(p, q), lt(q, p), not ((s | h) & (t | k)), not (s & t) and h == k and h != 0]
        if sum(cases) != 1: return False
    for p, q, r in combinations(a, 3):
        if p[1] and p[1] == q[1] == r[1]:
            for x, y, z in [(p, q, r), (p, r, q), (q, r, p)]:
                if not (x[0] & y[0]) and (sub(x[0] | y[0], z[0]) or not ((x[0] | y[0]) & z[0])):
                    return False
    return True


def source_graph(pairs):
    """Literal source order, cubic Hasse test, then source Algorithm 3."""
    a = list(pairs)
    edges = {(q, p) for p in a for q in a if lt(p, q)
        and not any(lt(p, r) and lt(r, q) for r in a)}
    original = set(edges)
    for v in a:
        parents = [u for u, w in original if w == v]
        if len(parents) == 1 and parents[0][1] == v[0]:
            u = parents[0]; h = u[1]
            while u[1] == h:
                ps = [w for w, z in original if z == u]
                assert len(ps) == 1
                u = ps[0]
            edges.add((u, v))
    return original, edges


def members(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b


def fast_graph(pairs, n):
    """Descending stable counting sort, taxon-pointer scan, fibre leaves."""
    a = list(pairs)
    # Two stable bucket passes implement the lexicographic key, O(n+M).
    h_buckets = [[] for _ in range(n+1)]
    for p in a: h_buckets[p[1].bit_count()].append(p)
    s_buckets = [[] for _ in range(n+1)]
    for bucket in h_buckets:
        for p in bucket: s_buckets[p[0].bit_count()].append(p)
    order = [p for bucket in reversed(s_buckets) for p in reversed(bucket)]
    last = [None]*n; parent = {}; updates = 0
    for p in order:
        x = next(members(p[0]))
        parent[p] = last[x]
        # The choice of taxon is immaterial, a useful independent assertion.
        assert all(last[y] == parent[p] for y in members(p[0]))
        for y in members(p[0]): last[y] = p; updates += 1
    nonminimal = set()
    for p, q in parent.items():
        if p[1] and q is not None and q[1] == p[1]: nonminimal.add(q)
    fibres = {}
    for p in a:
        if p[1] and p not in nonminimal: fibres.setdefault(p[1], []).append(p)
    edges = set(); hasse = set()
    for p in a:
        mins = fibres.get(p[0], []) if p[1] == 0 else []
        assert len(mins) <= 2
        if mins:
            for q in mins: edges.add((q, p)); hasse.add((q, p))
            if len(mins) == 1:
                assert parent[p] is not None
                edges.add((parent[p], p))
        elif parent[p] is not None:
            edges.add((parent[p], p)); hasse.add((parent[p], p))
    assert updates == sum(p[0].bit_count() for p in a) <= n*len(a)
    return hasse, edges, parent


def check_graph(pairs, n, edges, strict_parent):
    """Recompute descendant and dominator leaf sets from actual adjacency."""
    full = (1 << n)-1; root = (full, 0); a = set(pairs)
    children = {p: {v for u, v in edges if u == p} for p in a}
    parents = {p: {u for u, v in edges if v == p} for p in a}
    assert all(len(children[p]) != 1 and len(parents[p]) <= 2 for p in a)
    assert {p for p in a if not parents[p]} == {root}
    assert {p for p in a if not children[p]} == {(1 << i, 0) for i in range(n)}
    def reach(u, excluded=None):
        todo = [] if u == excluded else [u]; out = set()
        while todo:
            v = todo.pop()
            if v in out: continue
            out.add(v)
            todo.extend(z for z in children[v] if z != excluded)
        return out
    assert reach(root) == a
    for p in a:
        descendants = reach(p)
        assert not any(p in reach(c) for c in children[p])
        avoiding = reach(root, p)
        c = sum(1 << i for i in range(n) if (1 << i, 0) in descendants)
        s = sum(1 << i for i in range(n) if (1 << i, 0) not in avoiding)
        assert (s, c & ~s) == p
    # Independent all-vertex dominator calculation confirms the scan tree.
    dominators = {v: {u for u in a if v not in reach(root, u)} for v in a}
    for v in a - {root}:
        strict = dominators[v] - {v}
        immediate = [u for u in strict if all(w in dominators[u] for w in strict)]
        assert immediate == [strict_parent[v]]


def check_production(pairs, n, hasse, edges, strict_parent):
    a = sorted(pairs)
    def bits(mask):
        return ''.join('1' if mask & (1 << i) else '0' for i in range(n))
    out = reconstruct([(bits(s), bits(h)) for s, h in a])
    assert {(a[u], a[v]) for u, v in out.edges} == edges
    assert {(a[u], a[v]) for u, v in out.hasse_edges} == hasse
    assert {a[v]: None if p is None else a[p] for v, p in enumerate(out.strict_parent)} == strict_parent
    assert a[out.root] == ((1 << n)-1, 0)
    assert [a[v] for v in out.leaf_vertices] == [(1 << i, 0) for i in range(n)]
    assert out.pointer_writes == sum(s.bit_count() for s, h in a)


def universe(n):
    full = (1 << n)-1
    return [(s, h) for s in range(1, full+1) for h in range(full+1) if not s & h]


def run(write=False):
    tested = 0; retic = 0; exhaustive = {}
    for n in range(1, 4):
        base = {(1 << n)-1, *(1 << i for i in range(n))}
        base = {(s, 0) for s in base}
        opts = [p for p in universe(n) if p not in base]
        count = 0
        for code in range(1 << len(opts)):
            a = base | {p for j, p in enumerate(opts) if code >> j & 1}
            if not compatible(a, n): continue
            slow_h, slow_n = source_graph(a)
            fast_h, fast_n, par = fast_graph(a, n)
            assert slow_h == fast_h and slow_n == fast_n
            check_production(a, n, fast_h, fast_n, par)
            check_graph(a, n, fast_n, par)
            count += 1; tested += 1; retic += sum(len([e for e in fast_n if e[1] == p]) == 2 for p in a)
        exhaustive[str(n)] = count
    rng = random.Random(196033)
    for n in range(4, 10):
        allp = universe(n)
        for repetition in range(60):
            a = {((1 << n)-1, 0)} | {(1 << i, 0) for i in range(n)}
            rng.shuffle(allp)
            for p in allp[:min(len(allp), 500)]:
                b = a | {p} | ({(p[1], 0)} if p[1] else set())
                if compatible(b, n): a = b
            sh, sn = source_graph(a); fh, fn, par = fast_graph(a, n)
            assert (sh, sn) == (fh, fn)
            check_production(a, n, fh, fn, par)
            check_graph(a, n, fn, par)
            tested += 1; retic += sum(len([e for e in fn if e[1] == p]) == 2 for p in a)
    report = dict(exhaustive_valid_systems=exhaustive, total_systems=tested,
        total_reticulation_vertices=retic, random_seed=196033,
        hasse_and_augmented_graph_equality=True, actual_encoding_recomputed=True,
        actual_dominator_tree_verified=True, production_algorithm_verified=True,
        lean_compilation='not run')
    print(json.dumps(report, indent=2))
    if write: (Path(__file__).with_name('results.json')).write_text(json.dumps(report, indent=2)+'\n')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(); parser.add_argument('--write', action='store_true')
    run(parser.parse_args().write)
