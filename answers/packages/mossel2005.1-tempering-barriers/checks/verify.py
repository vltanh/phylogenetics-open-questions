#!/usr/bin/env python3
"""Exact supplementary checks, not a replacement for the general proof.

Uses only Python's standard library. Reconstructs actual five-leaf tree moves,
then checks the product-cut and cold-marginal bounds on rational MC3 kernels.
The rational targets test the new probability argument; they are not claimed
to be optimized likelihoods of an alignment.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product


LEAVES = frozenset(range(5))


def pairings(xs):
    a, *tail = sorted(xs)
    for b in tail:
        rest = set(tail) - {b}
        yield frozenset((frozenset((a, b)), frozenset(rest)))


TREES = tuple(p for middle in range(5) for p in pairings(LEAVES - {middle}))
A = TREES.index(frozenset((frozenset((0, 1)), frozenset((3, 4)))))
B = TREES.index(frozenset((frozenset((0, 4)), frozenset((1, 3)))))


def edges_for(cherries):
    middle = next(iter(LEAVES - frozenset().union(*cherries)))
    edges = {frozenset((5, middle)), frozenset((5, 6)), frozenset((5, 7))}
    for node, cherry in zip((6, 7), sorted(cherries, key=lambda c: tuple(sorted(c)))):
        edges.update(frozenset((node, leaf)) for leaf in cherry)
    return edges


def adjacency(edges):
    d = defaultdict(set)
    for edge in edges:
        u, v = tuple(edge)
        d[u].add(v)
        d[v].add(u)
    return d


def canonical(edges):
    d = adjacency(edges)
    assert set(d) >= LEAVES
    assert all(len(d[v]) == (1 if v in LEAVES else 3) for v in d)
    cs = frozenset(frozenset(d[v] & LEAVES) for v in d if v not in LEAVES
                   and len(d[v] & LEAVES) == 2)
    assert len(cs) == 2
    return TREES.index(cs)


def component(edges, start):
    d = adjacency(edges)
    seen, todo = {start}, [start]
    while todo:
        v = todo.pop()
        for w in d[v] - seen:
            seen.add(w)
            todo.append(w)
    return seen


def suppress(edges, v):
    edges = set(edges)
    ns = adjacency(edges)[v]
    if v not in LEAVES and len(ns) == 2:
        a, b = tuple(ns)
        edges.remove(frozenset((v, a)))
        edges.remove(frozenset((v, b)))
        edges.add(frozenset((a, b)))
    return edges


def spr_neighbors(t):
    edges = edges_for(TREES[t])
    out = set()
    for cut in edges:
        for u, v in (tuple(cut), tuple(reversed(tuple(cut)))):
            rest = edges - {cut}
            core_nodes = component(rest, v)
            core_edges = {e for e in rest if e <= core_nodes}
            core_edges = suppress(core_edges, v)
            pruned_edges = {e for e in rest if not e <= core_nodes}
            for target in core_edges:
                x, y = tuple(target)
                candidate = (core_edges - {target}) | pruned_edges | {
                    frozenset((x, 9)), frozenset((y, 9)), frozenset((u, 9))}
                out.add(canonical(candidate))
    out.discard(t)
    return out


def nni_neighbors(t):
    edges = edges_for(TREES[t])
    d = adjacency(edges)
    out = set()
    for cut in edges:
        u, v = tuple(cut)
        if u in LEAVES or v in LEAVES:
            continue
        for x in d[u] - {v}:
            for y in d[v] - {u}:
                candidate = (edges - {frozenset((u, x)), frozenset((v, y))}) | {
                    frozenset((u, y)), frozenset((v, x))}
                out.add(canonical(candidate))
    out.discard(t)
    return out


def delete_leaf(t, v):
    c = next(c for c in TREES[t] if v not in c)
    return frozenset((c, (LEAVES - {v}) - c))


def encoded_neighbors(t):
    return {u for u in range(15) if u != t and
            (TREES[t] & TREES[u] or
             any(delete_leaf(t, v) == delete_leaf(u, v) for v in LEAVES))}


def topology_checks():
    assert len(TREES) == len(set(TREES)) == 15
    assert (A, B) == (6, 8)
    neighbors = [encoded_neighbors(t) for t in range(15)]
    for t in range(15):
        assert canonical(edges_for(TREES[t])) == t
        assert spr_neighbors(t) == neighbors[t]
        assert nni_neighbors(t) <= neighbors[t]
        assert len(nni_neighbors(t)) == 4
        for u in neighbors[t]:
            assert t in neighbors[u]
    assert B not in neighbors[A] and A not in neighbors[B]
    assert all(delete_leaf(A, v) != delete_leaf(B, v) for v in LEAVES)
    return neighbors


def normalize(weights):
    total = sum(weights, F(0))
    return [w / total for w in weights]


def kernel_check(neighbors, hidden, epsilon, steps=12):
    # A finite continuous-parameter surrogate with arbitrary within-topology
    # variation. Base posterior weights are squares, so beta=1/2 is rational.
    states = [(t, h) for t in range(15) for h in range(hidden)]
    index = {s: i for i, s in enumerate(states)}
    roots = [(F(1) if t == A else F(9, 8) if t == B else epsilon) * F(h + 2, 2)
             for t, h in states]
    weight = [[w*w for w in roots], roots]
    marginal = [normalize(ws) for ws in weight]
    allowed = [{j for j, (u, _) in enumerate(states)
                if j != i and (u == t or u in neighbors[t])}
               for i, (t, _) in enumerate(states)]
    den = max(map(len, allowed)) + 1
    local = []
    for w in weight:
        rows = []
        for i in range(len(states)):
            row = {j: min(F(1), w[j]/w[i])/den for j in allowed[i]}
            row[i] = 1 - sum(row.values(), F(0))
            rows.append(row)
        local.append(rows)
    configs = list(product(range(len(states)), repeat=2))
    pi = {x: marginal[0][x[0]] * marginal[1][x[1]] for x in configs}
    P = {}
    for x in configs:
        row = defaultdict(F)
        for coordinate in range(2):
            for nxt, prob in local[coordinate][x[coordinate]].items():
                y = list(x)
                y[coordinate] = nxt
                row[tuple(y)] += prob / 4
        swapped = (x[1], x[0])
        acc = min(F(1), pi[swapped] / pi[x])
        row[swapped] += acc/2
        row[x] += (1-acc)/2
        assert sum(row.values(), F(0)) == 1
        assert min(row.values()) >= 0
        P[x] = row
    for x, row in P.items():
        for y, p in row.items():
            assert pi[x] * p == pi[y] * P[y].get(x, 0)
    S = {x for x in configs if all(states[i][0] == A for i in x)}
    E = {x for x in configs if sum(states[i][0] == A for i in x) == 1
         and any(states[i][0] not in (A, B) for i in x)}
    pS = sum(pi[x] for x in S)
    a = [sum(m[i] for i, (t, _) in enumerate(states) if t == A) for m in marginal]
    c = [sum(m[i] for i, (t, _) in enumerate(states) if t not in (A, B))
         for m in marginal]
    q = sum((ci/ai for ai, ci in zip(a, c)), F(0))
    assert pS == a[0]*a[1]
    assert sum(pi[x] for x in E) == q*pS
    assert a[0] < F(1, 2)
    flow = sum(pi[x]*p for x in S for y, p in P[x].items() if y not in S)
    assert flow <= q*pS
    for x in S:
        assert all(y in S or y in E or p == 0 for y, p in P[x].items())
    initial = {x: pi[x]/pS for x in S}
    dist = initial
    min_bias = F(1)
    for n in range(steps + 1):
        cold_a = sum(p for x, p in dist.items() if states[x[0]][0] == A)
        bias = cold_a-a[0]
        assert bias >= F(1, 2)-n*q
        assert sum(p for x, p in dist.items() if x not in S) <= n*q
        min_bias = min(min_bias, bias)
        if n < steps:
            nxt = defaultdict(F)
            for x, p in dist.items():
                for y, pxy in P[x].items():
                    nxt[y] += p*pxy
            dist = nxt
    return len(configs), len(P), min_bias


def main():
    neighbors = topology_checks()
    print(f"15 tree encodings; {sum(map(len, neighbors))//2} SPR edges; exact SPR/encoding agreement")
    print("Mossel--Vigoda peak pair: no NNI/SPR/TBR edge; all five deletion quartets differ")
    for hidden, eps in [(1, F(1, 32)), (2, F(1, 64))]:
        configs, _, min_bias = kernel_check(neighbors, hidden, eps)
        print(f"Exact MC3: {configs} replica configurations, 13 time points, "
              f"minimum cold-event bias {float(min_bias):.6f}")
    print("PASS: all exact topology, detailed-balance, product-cut, and cold-marginal checks")


if __name__ == "__main__":
    main()
