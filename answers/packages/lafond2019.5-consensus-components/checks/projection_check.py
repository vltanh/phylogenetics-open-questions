"""Verify the score average over all proxy pairs with explicit unrooted graphs."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check import binary_trees
from solver import solve


def link(graph, a, b):
    graph.setdefault(a, set()).add(b)
    graph.setdefault(b, set()).add(a)


def unlink_vertex(graph, v):
    for w in graph.pop(v):
        graph[w].remove(v)


def suppress(graph, v):
    a, b = graph[v]
    unlink_vertex(graph, v)
    link(graph, a, b)


def unrooted_graph(tree, n):
    graph = {}
    internal = iter(range(n, 2*n+1))

    def visit(t):
        if isinstance(t, int):
            return t
        a, b = (visit(child) for child in t)
        v = next(internal)
        link(graph, v, a)
        link(graph, v, b)
        return v

    root = visit(tree)
    suppress(graph, root)
    return graph


def prune(graph, retained):
    graph = {v: set(adj) for v, adj in graph.items()}
    pending = [v for v in graph if len(graph[v]) == 1 and v not in retained]
    while pending:
        v = pending.pop()
        w, = graph[v]
        unlink_vertex(graph, v)
        if len(graph[w]) == 1 and w not in retained:
            pending.append(w)
    for v in list(graph):
        if len(graph[v]) == 2:
            suppress(graph, v)
    return graph


def leaves_on_side(graph, start, blocked):
    leaves = set()
    pending = [(start, blocked)]
    while pending:
        v, previous = pending.pop()
        if len(graph[v]) == 1:
            leaves.add(v)
        for w in graph[v] - {previous}:
            pending.append((w,v))
    return leaves


def signature(graph):
    taxa = set(v for v in graph if len(graph[v]) == 1)
    anchor = min(taxa)
    return {frozenset(side) for a in graph for b in graph[a] if a < b
            for child in (leaves_on_side(graph, a,b),)
            for side in [taxa - child if anchor in child else child]
            if 2 <= len(side) <= len(taxa) - 2}


def quartet_pair(graph, quad):
    clipped = prune(graph, set(quad))
    center = next(v for v in clipped if len(clipped[v]) == 3)
    left = {v for v in clipped[center] if len(clipped[v]) == 1}
    partner = left if min(quad) in left else set(quad) - left
    return frozenset(partner)


def project(graph, A, B, a, b, n):
    left = prune(graph, A | {b})
    right = prune(graph, B | {a})
    proxy_left, = left[b]
    proxy_right, = right[a]
    unlink_vertex(left,b)
    unlink_vertex(right,a)
    def rename(x):
        return x if x < n else x + 2*n
    right = {rename(v): {rename(w) for w in adjacent} for v,adjacent in right.items()}
    assert not left.keys() & right.keys()
    joined = left | right
    link(joined, proxy_left, rename(proxy_right))
    assert all(len(adj) == (1 if v < n else 3) for v,adj in joined.items())
    return joined


def check_projection():
    rng = Random(712)
    n = 7
    quads = list(combinations(range(n),4))
    trees = binary_trees(n)
    graphs = [unrooted_graph(tree,n) for tree in trees]
    signatures = [signature(g) for g in graphs]
    selected = set((3,4,5,6))
    direct = [i for i, sig in enumerate(signatures) if frozenset(selected) in sig]
    assert direct
    for _ in range(16):
        i = rng.choice(direct)
        B = set(rng.choice(sorted(signatures[i], key=lambda s: (len(s), tuple(sorted(s))))))
        A = set(range(n)) - B
        allowed = [j for j, sig in enumerate(signatures) if frozenset(B) in sig]
        family = [rng.choice(allowed) for _ in range(4)]
        k = len(family)
        votes = {Q: Counter(quartet_pair(graphs[j],Q) for j in family) for Q in quads}
        candidate = rng.choice(graphs)
        base_codes = {Q: quartet_pair(candidate,Q) for Q in quads}
        old = sum(votes[Q][code] for Q,code in base_codes.items())
        missed = 0
        for Q, value in base_codes.items():
            fixed = A & set(Q)
            if len(fixed) == 2:
                target = fixed if min(Q) in fixed else B & set(Q)
                missed += value != frozenset(target)
        totals = []
        for a,b in product(sorted(A), sorted(B)):
            projected = project(candidate,A,B,a,b,n)
            assert frozenset(B) in signature(projected)
            totals.append(sum(votes[Q][quartet_pair(projected,Q)] for Q in quads))
        assert sum(totals) == len(A)*len(B)*(old+k*missed)
        ans = solve([trees[j] for j in family])
        consensus = set.intersection(*(signatures[j] for j in family))
        scores = [sum(votes[Q][quartet_pair(g,Q)] for Q in quads) for g in graphs]
        optimum = max(scores)
        assert ans['score'] == optimum and ans['optima'] == scores.count(optimum)
        assert all(consensus <= sig for sig, score in zip(signatures,scores) if score == optimum)
    print('Exact graph-based proxy averages and unrestricted optimum counts agree.')


if __name__ == '__main__':
    check_projection()
