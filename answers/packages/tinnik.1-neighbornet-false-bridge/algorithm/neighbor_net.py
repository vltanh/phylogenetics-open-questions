#!/usr/bin/env python3
"""Exact 2007 Neighbor-Net ordering recurrence, with an explicit tie convention.

Independent implementation from the published equations, not vendor code.
Uses only the Python standard library. This is a specified mathematical variant,
not a claim about the tie handling of a current SplitsTree or phangorn release.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product


def canonical(order):
    order = tuple(order)
    k = order.index(min(order))
    order = order[k:] + order[:k]
    return min(order, (order[0],) + tuple(reversed(order[1:])))


def scores(clusters, d):
    m = len(clusters)
    avg = lambda a, b: sum((d[x, y] for x in a for y in b), F(0)) / (len(a) * len(b))
    cd = {(i, j): avg(clusters[i], clusters[j]) if i != j else F(0)
          for i in range(m) for j in range(m)}
    rows = [sum((cd[i, j] for j in range(m)), F(0)) for i in range(m)]
    return {(i, j): (m - 2) * cd[i, j] - rows[i] - rows[j]
            for i, j in combinations(range(m), 2)}


def endpoint_scores(clusters, d, i, j):
    a, b = clusters[i], clusters[j]
    other = [c for k, c in enumerate(clusters) if k not in (i, j)]
    row = lambda x: (sum((sum((d[x, z] for z in c), F(0)) / len(c) for c in other), F(0))
                     + sum((d[x, z] for z in a + b if z != x), F(0)))
    mh = len(clusters) + len(a) + len(b) - 2
    return {(x, y): (mh - 2) * d[x, y] - row(x) - row(y) for x, y in product(a, b)}


def reduce_chain(clusters, d, index, reverse=False):
    c = clusters[index][::-1] if reverse else clusters[index]
    x, y, z = c[:3]
    active = sorted({a for cc in clusters for a in cc})
    u, v = max(active) + 1, max(active) + 2
    old = [a for a in active if a not in (x, y, z)]
    dd = {(a, b): d[a, b] for a in old for b in old}
    dd[u, u] = dd[v, v] = F(0)
    dd[u, v] = dd[v, u] = (d[x, y] + d[x, z] + d[y, z]) / 3
    for a in old:
        dd[u, a] = dd[a, u] = (2 * d[x, a] + d[y, a]) / 3
        dd[v, a] = dd[a, v] = (d[y, a] + 2 * d[z, a]) / 3
    cc = [other for k, other in enumerate(clusters) if k != index] + [(u, v) + c[3:]]
    return cc, dd, (x, y, z, u, v)


def expand(order, record):
    x, y, z, u, v = record
    order = tuple(order)
    if {order[0], order[-1]} == {u, v}:
        order = order[1:] + order[:1]
    i, j = order.index(u), order.index(v)
    assert abs(i - j) == 1
    return order[:min(i, j)] + ((x, y, z) if i < j else (z, y, x)) + order[max(i, j) + 1:]


def merge(clusters, i, j, x, y):
    a, b = clusters[i], clusters[j]
    c = (a if a[-1] == x else a[::-1]) + (b if b[0] == y else b[::-1])
    return [other for k, other in enumerate(clusters) if k not in (i, j)] + [c]


def lex_order(D):
    """Sort clusters lexicographically; minimize (score,index/endpoint pair).

    A long cluster is reduced in its stored orientation, using its first three
    nodes; labels are max(active)+1 and +2. For at most three active nodes,
    concatenate the sorted clusters. Reverse the reduction stack to expand.
    """
    trace = []
    d = {(i, j): F(D[i][j]) for i in range(len(D)) for j in range(len(D))}

    def visit(clusters, d):
        clusters = tuple(sorted(tuple(c) for c in clusters))
        active = sorted({x for c in clusters for x in c})
        if len(active) <= 3:
            answer = sum(clusters, ())
            trace.append({'kind': 'base', 'clusters': clusters, 'order': answer})
            return answer
        large = next((k for k, c in enumerate(clusters) if len(c) > 2), None)
        if large is not None:
            cc, dd, record = reduce_chain(clusters, d, large)
            trace.append({'kind': 'reduce', 'clusters': clusters, 'record': record})
            answer = expand(visit(cc, dd), record)
            trace.append({'kind': 'expand', 'record': record, 'order': answer})
            return answer
        q = scores(clusters, d)
        i, j = min(q, key=lambda ij: (q[ij], ij))
        qq = endpoint_scores(clusters, d, i, j)
        x, y = min(qq, key=lambda xy: (qq[xy], xy))
        trace.append({'kind': 'select', 'clusters': clusters, 'selected': (i, j),
                      'q': q[i, j], 'ties': [ij for ij in q if q[ij] == q[i, j]],
                      'endpoints': (x, y), 'endpoint_q': qq[x, y],
                      'endpoint_ties': [xy for xy in qq if qq[xy] == qq[x, y]],
                      'cluster_scores': [(ij, q[ij]) for ij in q],
                      'endpoint_scores': [(xy, qq[xy]) for xy in qq]})
        return visit(merge(clusters, i, j, x, y), d)

    return visit([(i,) for i in range(len(D))], d), trace


def all_orders(D):
    """Enumerate all exact score ties and both long-cluster orientations.

    Canonicalization identifies orders under rotation and reversal. This is a
    deterministic exhaustive diagnostic; counting orders does not give their
    probabilities under any random tie mechanism.
    """
    d = {(i, j): F(D[i][j]) for i in range(len(D)) for j in range(len(D))}

    def encode(clusters, d):
        clusters = tuple(sorted(tuple(c) for c in clusters))
        active = tuple(sorted({x for c in clusters for x in c}))
        return clusters, active, tuple(d[a, b] for a in active for b in active)

    @lru_cache(None)
    def visit(clusters, active, flat):
        n = len(active)
        d = {(a, b): flat[i*n+j] for i, a in enumerate(active) for j, b in enumerate(active)}
        if n <= 3:
            return frozenset({canonical(sum(clusters, ()))})
        large = next((k for k, c in enumerate(clusters) if len(c) > 2), None)
        result = set()
        if large is not None:
            for reverse in (False, True):
                cc, dd, record = reduce_chain(clusters, d, large, reverse)
                for answer in visit(*encode(cc, dd)):
                    result.add(canonical(expand(answer, record)))
        else:
            q = scores(clusters, d)
            best = min(q.values())
            for (i, j), score in q.items():
                if score != best:
                    continue
                qq = endpoint_scores(clusters, d, i, j)
                endpoint_best = min(qq.values())
                for (x, y), es in qq.items():
                    if es == endpoint_best:
                        result.update(visit(*encode(merge(clusters, i, j, x, y), d)))
        return frozenset(result)

    answer = visit(*encode([(i,) for i in range(len(D))], d))
    return answer, visit.cache_info().currsize


def split_matrix(order):
    n = len(order)
    pairs = list(combinations(range(n), 2))
    splits = [set(order[i+1:j+1]) for i, j in pairs]
    return splits, [[F((a in side) != (b in side)) for side in splits] for a, b in pairs]


def matvec(matrix, vector):
    return [sum((a*b for a, b in zip(row, vector)), F(0)) for row in matrix]


def bridge_sides(order, weights):
    splits, _ = split_matrix(order)
    whole = set(order)
    support = [s for s, w in zip(splits, weights) if w > 0]
    compatible = lambda a, b: not (a & b) or not (a-b) or not (b-a) or not (whole-(a | b))
    return sorted(tuple(sorted(side if 0 not in side else whole-side))
                  for side in support if 1 < len(side) < len(whole)-1
                  and all(compatible(side, t) for t in support))


def check_projection(D, order, weights):
    """Exact global NNLS certificate, independent of a numerical optimizer."""
    _, matrix = split_matrix(order)
    datum = [F(D[a][b]) for a, b in combinations(range(len(D)), 2)]
    residual = [a-b for a, b in zip(matvec(matrix, weights), datum)]
    gradient = matvec(list(zip(*matrix)), residual)
    assert all(w >= 0 for w in weights)
    assert all(g >= 0 for g in gradient)
    assert all(w*g == 0 for w, g in zip(weights, gradient))
    return {'residual': residual, 'gradient': gradient,
            'squared_residual': sum((r*r for r in residual), F(0)),
            'bridge_sides': bridge_sides(order, weights)}
