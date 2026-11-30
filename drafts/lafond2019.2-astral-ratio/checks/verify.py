#!/usr/bin/env python3
"""Independent literal graph checks for the ASTRAL ratio construction."""
from collections import deque
from functools import lru_cache
from itertools import combinations
from math import comb
from fractions import Fraction
from pathlib import Path


def construction(k, m, moved=None, stationary=0):
    """Join three rooted caterpillars, optionally relocating one A leaf."""
    a_count = k + stationary
    graph = {i: set() for i in range(a_count + 2 * m)}
    next_node = a_count + 2 * m

    def edge(a, b):
        graph[a].add(b)
        graph[b].add(a)

    def node():
        nonlocal next_node
        z = next_node
        next_node += 1
        graph[z] = set()
        return z

    def comb_tree(labels):
        if len(labels) == 1:
            return labels[0]
        z = node()
        edge(z, labels[0])
        edge(z, comb_tree(labels[1:]))
        return z

    aa = [x for x in range(a_count) if x != moved]
    ca = comb_tree(aa)
    cc = comb_tree(list(range(a_count, a_count + m)))
    # Match the Lean outgroup convention: from the last D leaf, the
    # remaining D taxa occur in increasing order toward the central fork.
    d_labels = list(range(a_count + m, a_count + 2 * m))
    dd = comb_tree(list(reversed(d_labels[:-1])) + d_labels[-1:])
    if moved is not None:
        z = node()
        edge(z, cc)
        edge(z, moved)
        cc = z
    z = node()
    for child in (ca, cc, dd):
        edge(z, child)
    assert all(len(v) in (1, 3) for v in graph.values())
    assert sum(map(len, graph.values())) == 2 * (len(graph) - 1)
    return graph


def distances(graph, n):
    out = []
    for s in range(n):
        d = {s: 0}
        todo = deque([s])
        while todo:
            u = todo.popleft()
            for v in graph[u]:
                if v not in d:
                    d[v] = d[u] + 1
                    todo.append(v)
        out.append([d[t] for t in range(n)])
    return out


def profile(graph, n, supports):
    ds = distances(graph, n)
    result = []
    for a, b, c, d in supports:
        sums = [ds[a][b] + ds[c][d], ds[a][c] + ds[b][d], ds[a][d] + ds[b][c]]
        z = min(sums)
        assert sums.count(z) == 1
        result.append(sums.index(z))
    return tuple(result)


def clusters(graph, n, root):
    out = set()
    todo = [(root, None)]
    parent = {}
    order = []
    while todo:
        u, p = todo.pop()
        parent[u] = p
        order.append(u)
        todo.extend((v, u) for v in graph[u] if v != p)
    below = {}
    for u in reversed(order):
        s = (1 << u) if u < n else 0
        for v in graph[u]:
            if parent.get(v) == u:
                s |= below[v]
        below[u] = s
        if u != root:
            out.add(s)
    return out


def compatible(a, b):
    return not (a & b) or (a & b) == a or (a & b) == b


def astral_dp(n, allowed, supports, counts, root):
    """Exact split-union DP; quartet contributions counted at both endpoints."""
    allmask = (1 << n) - 1
    nonroot = allmask ^ (1 << root)
    allowed = set(allowed)
    assert nonroot in allowed

    def node_weight(a, b, c):
        value = 0
        for q, weights in zip(supports, counts):
            groups = [0 if (a >> t) & 1 else 1 if (b >> t) & 1 else 2 for t in q]
            numbers = [groups.count(g) for g in range(3)]
            if sorted(numbers) != [1, 1, 2]:
                continue
            pair = tuple(i for i, g in enumerate(groups) if g == numbers.index(2))
            state = 0 if pair in ((0, 1), (2, 3)) else 1 if pair in ((0, 2), (1, 3)) else 2
            value += weights[state]
        return value

    @lru_cache(None)
    def solve(s):
        if s.bit_count() == 1:
            return 0, frozenset([s])
        best = (-10**30, None)
        first = s & -s
        for a in allowed:
            if a == s or (a & s) != a or not (a & first):
                continue
            b = s ^ a
            if b not in allowed:
                continue
            va, sa = solve(a)
            vb, sb = solve(b)
            if sa is None or sb is None:
                continue
            val = va + vb + node_weight(a, b, allmask ^ s)
            if val > best[0]:
                best = val, sa | sb | {s}
        return best

    score, splits = solve(nonroot)
    assert score % 2 == 0
    return score // 2, splits


def check(k, m, run_dp=False, stationary=0):
    a_count = k + stationary
    n = a_count + 2 * m
    qs = list(combinations(range(n), 4))
    true_graph = construction(k, m, stationary=stationary)
    true = profile(true_graph, n, qs)
    inputs = [construction(k, m, x, stationary=stationary) for x in range(k)]
    tables = [profile(g, n, qs) for g in inputs]
    cnt = [[sum(t[i] == r for t in tables) for r in range(3)] for i in range(len(qs))]
    opt = sum(k - w[t] for w, t in zip(cnt, true))
    expected = (k * (a_count - 1) * m*m + 2*m*stationary*comb(k,2)
                + 4*m*comb(k, 3) + stationary*comb(k,3) + 2*comb(k, 4))
    assert opt == expected
    total_errors = 0
    for q, t, w in zip(qs, true, cnt):
        if w[t] == k:
            assert sorted(w) == [0, 0, k]
        elif w[t] == k - 1:
            assert sorted(w[j] for j in range(3) if j != t) == [0,1]
            total_errors += 1
        else:
            assert w[t] == k - 2 and all(w[j] == 1 for j in range(3) if j != t)
            total_errors += 2
    assert total_errors == opt
    a = (1 << a_count) - 1
    c = ((1 << m) - 1) << a_count
    root = n - 1
    allowed = set().union(*(clusters(g, n, root) for g in inputs))
    assert a not in allowed
    crossing = {s for s in allowed if not compatible(a, s)}
    assert crossing == {c | (1 << x) for x in range(k)}
    for x in range(k):
        for y in range(a_count):
            if x == y:
                continue
            for z in range(a_count, a_count+m):
                for w in range(a_count+m, n):
                    q = tuple(sorted((x, y, z, w)))
                    i = qs.index(q)
                    assert tables[x][i] != true[i]
                    assert cnt[i][tables[x][i]] == 1
    lower = opt + ((k - 3) * (k - 1) + stationary*(k-2)) * m*m
    relocated0 = sum(k-w[t] for w,t in zip(cnt,tables[0]))
    assert relocated0 == lower
    result = {"k": k, "H":stationary, "M": m, "taxa": n, "OPT": opt, "restricted_OPT":lower, "ratio": lower / opt}
    if run_dp:
        score, solution = astral_dp(n, allowed, qs, cnt, root)
        restricted = k*len(qs) - score
        assert restricted == lower
        assert any(s in crossing for s in solution)
        unrestricted, _ = astral_dp(n, set(range(1, 1 << n)) - {s for s in range(1, 1 << n) if s & (1 << root)}, qs, cnt, root)
        assert k*len(qs) - unrestricted == opt
        result.update(restricted=restricted, actual_ratio=restricted/opt)
    return result


def main():
    import json
    report = []
    for k, m in [(3,1), (4,1), (4,2), (5,2), (6,2), (4,3), (5,3), (8,4), (10,6)]:
        report.append(check(k, m, run_dp=(k + 2*m <= 10)))
    for k,h,m in [(3,1,1),(3,2,2),(4,2,2),(4,4,3),(5,5,4),(7,5,5)]:
        report.append(check(k,m,stationary=h,run_dp=(k+h+2*m<=10)))
    for k in range(4,101):
        m=k*k
        opt=k*(k-1)*m*m+4*m*comb(k,3)+2*comb(k,4)
        lower=opt+(k-3)*(k-1)*m*m
        assert k*lower > (2*k-4)*opt
    quantitative = 0
    for k in range(3,101):
        for t in (1,k,k*k):
            opt=k*t**3+2*k*(k-1)*t*t+5*comb(k,3)*t+2*comb(k,4)
            gap=(k-2)*t**3+(k-1)*(k-3)*t*t
            difference=Fraction(2*k-2,k)-Fraction(opt+gap,opt)
            assert 0 < difference < Fraction((k-1)**2,k*t) < Fraction(k,t)
            if t==k*k:
                assert Fraction(opt+gap,opt) > Fraction(2*k-3,k)
            quantitative += 1
    result={"graph_instances":len(report), "instances":report,
            "exact_subset_dp_instances":sum("restricted" in r for r in report),
            "original_family_ratio_inequalities":97,
            "strengthened_quantitative_checks":quantitative,
            "lean_compilation":"not run", "result":"PASS"}
    text=json.dumps(result,indent=2)+"\n"
    Path(__file__).with_name("verification-results.json").write_text(text)
    print(text,end="")


if __name__ == "__main__":
    main()
