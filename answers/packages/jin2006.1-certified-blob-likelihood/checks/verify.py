#!/usr/bin/env python3
"""Compare direct graph pruning, full feasible tables and the transfer plan."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json

STATES = range(4)
ALPHA = Q(8295, 8176)


def channel(a, b):
    return Q(5, 8) if a == b else Q(1, 8)


def inheritance(s):
    return Q(14, 39) if s else Q(25, 39)


def gall_raw(s, v):
    return sum(channel(v, x) * channel(v, y) * channel(x, 0) * channel(y, 1)
               * ((x == h) if s else channel(y, h)) * channel(h, 0)
               for x, y, h in product(STATES, repeat=3))


RAW = tuple(tuple(gall_raw(s, a) for a in STATES) for s in (False, True))
W = tuple(tuple(inheritance(s) * x for x in RAW[int(s)]) for s in (False, True))
M = tuple(max(W[0][a], W[1][a]) for a in STATES)


def stem(v):
    return tuple(sum(channel(a, b) * v[b] for b in STATES) for a in STATES)


def point_product(x, y):
    return tuple(a * b for a, b in zip(x, y))


def mean(v):
    return sum(v) / 4


def buds(t):
    return 1 if t is None else buds(t[0]) + buds(t[1])


def comb(n):
    return None if n == 1 else (None, comb(n - 1))


@lru_cache(None)
def shapes(n):
    if n == 1:
        return (None,)
    return tuple((l, r) for k in range(1, n)
                 for l in shapes(k) for r in shapes(n - k))


def eval_plan(t, choices):
    it = iter(choices)

    def go(node):
        if node is None:
            return stem(W[next(it)])
        return stem(point_product(go(node[0]), go(node[1])))

    value = go(t)
    assert next(it, None) is None
    return value


def upper(t):
    if t is None:
        return stem(M)
    return stem(point_product(upper(t[0]), upper(t[1])))


def frontier(t, pareto=False):
    if t is None:
        raw = {stem(v) for v in W}
    else:
        raw = {stem(point_product(f, g))
               for f in frontier(t[0], pareto) for g in frontier(t[1], pareto)}
    if not pareto:
        return raw
    return {f for f in raw if not any(f != g and all(a <= b for a, b in zip(f, g))
                                    for g in raw)}


def explicit_graph(t):
    """Make the actual rooted binary HGT DAG, with distinct observed leaves.

    The graph does not contain the virtual stem above the root. Reticulation
    arcs carry identity transitions. All other arcs carry the 3/8 JC channel.
    """
    edges, observed, reticulations = [], {}, []
    next_vertex = 0

    def vertex():
        nonlocal next_vertex
        v = next_vertex
        next_vertex += 1
        return v

    def add(a, b, transfer=False):
        edges.append((a, b, transfer))

    def build(node):
        v = vertex()
        if node is not None:
            add(v, build(node[0]))
            add(v, build(node[1]))
            return v
        x, y, h, A, B, C = [vertex() for _ in range(6)]
        for a, b in ((v, x), (v, y), (x, A), (y, B), (y, h), (h, C)):
            add(a, b)
        add(x, h, True)
        observed.update({A: 0, B: 1, C: 0})
        reticulations.append((x, y, h))
        return v

    root = build(t)
    assert len(observed) == 3 * buds(t)
    indegree = {i: 0 for i in range(next_vertex)}
    outdegree = dict(indegree)
    for a, b, _ in edges:
        outdegree[a] += 1
        indegree[b] += 1
    assert indegree[root] == 0 and outdegree[root] == 2
    for v in range(next_vertex):
        if v == root:
            continue
        allowed = {(1, 0)} if v in observed else {(1, 2), (2, 1)}
        assert (indegree[v], outdegree[v]) in allowed
    # The only undirected nontrivial blocks are disjoint four-cycles; each has
    # one reticulation. The constructor's scaffold joins them only by bridges.
    return root, edges, observed, reticulations


def graph_likelihood(graph, choices):
    root, edges, observed, reticulations = graph
    removed = set()
    for s, (x, y, h) in zip(choices, reticulations):
        removed.add((y, h) if s else (x, h))
    children = {}
    for a, b, transfer in edges:
        if (a, b) not in removed:
            children.setdefault(a, []).append((b, transfer))

    @lru_cache(None)
    def prune(v, a):
        if v in observed:
            return Q(a == observed[v])
        ans = Q(1)
        for w, transfer in children.get(v, []):
            ans *= sum((Q(a == b) if transfer else channel(a, b)) * prune(w, b)
                       for b in STATES)
        return ans

    weight = Q(1)
    for s in choices:
        weight *= inheritance(s)
    return weight * sum(prune(root, a) for a in STATES) / 4


def main():
    assert W == ((Q(1225, 79872), Q(825, 79872), Q(375, 79872), Q(375, 79872)),
                 (Q(1344, 79872), Q(784, 79872), Q(336, 79872), Q(336, 79872)))
    assert mean(W[0]) == mean(W[1]) == Q(175, 19968)
    assert mean(M) == Q(973, 106496)
    assert mean(M) / mean(W[0]) == Q(417, 400)
    ratios = [stem(M)[a] / stem(w)[a] for w in W for a in STATES]
    assert min(ratios) == ALPHA
    assert stem(M)[0] == ALPHA * stem(W[1])[0]
    graph_cases, plan_cases = 0, 0
    for n in range(1, 6):
        for t in shapes(n):
            graph_cases += 1
            graph = explicit_graph(t)
            actual_values = []
            for choices in product((False, True), repeat=n):
                plan_cases += 1
                v = eval_plan(t, choices)
                q = graph_likelihood(graph, choices)
                assert q == mean(v)
                assert all(ALPHA ** n * x <= y for x, y in zip(v, upper(t)))
                actual_values.append(q)
            exact = max(actual_values)
            transfer = mean(eval_plan(t, (True,) * n))
            assert transfer == exact
            assert actual_values.count(exact) == (2 if n == 1 else 1)
            assert exact == max(map(mean, frontier(t)))
            assert exact == max(map(mean, frontier(t, pareto=True)))
            assert 0 < exact and ALPHA ** n * exact <= mean(upper(t))
    # Longer combs test growth without enumerating all scaffold shapes.
    long_cases = []
    for n in (6, 7, 8):
        t = comb(n)
        exact = max(mean(eval_plan(t, s)) for s in product((False, True), repeat=n))
        assert exact == mean(eval_plan(t, (True,) * n))
        bound = mean(upper(t))
        assert bound / exact >= ALPHA ** n
        long_cases.append({'galls': n, 'exact_ratio': str(bound / exact),
                           'guaranteed_factor': str(ALPHA ** n)})
    print(json.dumps({'status': 'passed', 'ordinary_JC_substitution': '3/8',
                      'local_ratio': '417/400', 'uniform_stem_factor': str(ALPHA),
                      'explicit_graphs': graph_cases, 'explicit_switchings': plan_cases,
                      'long_combs': long_cases}, indent=2))


if __name__ == '__main__':
    main()
