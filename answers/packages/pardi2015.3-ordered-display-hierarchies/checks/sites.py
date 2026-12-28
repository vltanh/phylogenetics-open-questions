"""Exact finite-window tests with latent switches and binary symmetric emissions."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod

from chains import evaluate, fixture, laws, matrix, multiply, states
from network import distance, observed, stacked


def dot(u, v):
    return sum(x * y for x, y in zip(u, v, strict=True))


def act(p, u):
    return [dot(row, u) for row in p]


def span(basis, row):
    row = list(row)
    for i, known in sorted(basis.items()):
        coeff = row[i]
        row = [a - coeff * b for a, b in zip(row, known, strict=True)]
    pivot = next((i for i, x in enumerate(row) if x), None)
    if pivot is not None:
        basis[pivot] = [Q(x, row[pivot]) for x in row]
    return pivot is not None


def forward_basis(p, e):
    n = len(p)
    basis, words, frontier = {}, {}, [((), [Q(1)] * n)]
    for _ in range(n):
        new = []
        for w, u in frontier:
            if span(basis, u):
                words[w] = u
                v = act(p, u)
                for x in range(len(e[0])):
                    new.append(((x,) + w, [v[i] * e[i][x] for i in range(n)]))
        frontier = new
    assert all(not span(dict(basis), u) for _, u in frontier)
    return basis, words


def hidden():
    # Three distinct Bernoulli columns are necessarily linearly dependent.
    bern = {'a': Q(1, 5), 'c': Q(1, 2), 'd': Q(4, 5)}

    def representation(first):
        switches, tree = fixture(Q(1, 2), first)
        pi, p = matrix(switches)
        columns = [bern[evaluate(tree, h)] for h in states(switches)]
        return pi, p, [(z, 1 - z) for z in columns]

    def difference(first, second):
        a, p, c = first
        b, q, d = second
        return (a + [-z for z in b], [row + [Q(0)] * len(q) for row in p] +
                [[Q(0)] * len(p) + row for row in q], c + d)

    def check(model, expect_same):
        pi, p, e = model
        basis, words = forward_basis(p, e)
        moved = {}
        for row in basis.values():
            assert span(moved, act(p, row))
            for symbol in set(e):
                mask = [x * int(v == symbol) for x, v in zip(row, e, strict=True)]
                assert not span(dict(basis), mask)
        assert len(basis) == len(moved)
        distinguishing = [w for w, v in words.items() if dot(pi, v)]
        assert bool(distinguishing) != expect_same
        assert all(2 < len(w) < len(p) for w in distinguishing)

    a, b = representation(True), representation(False)
    check(difference(a, b), False)
    pi, p, e = a
    permutation = [2, 3, 0, 1]
    renamed = ([pi[i] for i in permutation],
               [[p[i][j] for j in permutation] for i in permutation],
               [e[i] for i in permutation])
    check(difference(a, renamed), True)

    # A singular transition can hide an emission mixture even in arbitrarily long words.
    fresh = [[Q(1, 2), Q(1, 2)]] * 2
    one = ([Q(1, 2)] * 2, fresh, [(Q(1, 4), Q(3, 4)), (Q(3, 4), Q(1, 4))])
    two = ([Q(1)], [[Q(1)]], [(Q(1, 2), Q(1, 2))])
    pi, p, e = difference(one, two)
    basis, words = forward_basis(p, e)
    assert all(dot(pi, v) == 0 for v in words.values())
    assert span(dict(basis), [Q(1), Q(0), Q(0)])


def signs(attenuations):
    for bits in product((-1, 1), repeat=len(attenuations)):
        yield bits, prod((1 + t * sign) / 2
                         for sign, t in zip(bits, attenuations, strict=True))


def tripod(inner, outer, tips):
    e = []
    for j, tip in enumerate(tips):
        col = defaultdict(Q)
        for h, prob in signs([Q(0), *inner, *outer, tip]):
            root, a, b, t = h[0], h[1:4], h[4:7], h[7]
            key = (root * a[j] * t,) + tuple(root * x * y for x, y in zip(a, b, strict=True))
            col[key] += prob
        assert sum(col.values()) == 1 and min(col.values()) > 0
        e.append(col)
    return e


def verify_tripod(inner, outer, tips):
    e = tripod(inner, outer, tips)
    d = [1 - x*x for x in inner]
    scale = 1 + sum(z*z / v for z, v in zip(inner, d, strict=True))
    symbols = list(e[0])
    left = []
    for i in range(3):
        row = []
        for x in symbols:
            score = [x[0] * x[j+1] / outer[j] for j in range(3)]
            aggregate = sum(score[j] * inner[j] / d[j] for j in range(3))
            row.append((score[i] - inner[i] * aggregate / scale) / (d[i] * tips[i]))
        left.append(row)
    em = [[col[x] for col in e] for x in symbols]
    assert multiply(left, em) == [[int(i == j) for j in range(3)] for i in range(3)]
    for j, col in enumerate(e):
        def moment(u, v):
            return sum(x[u] * x[v] * p for x, p in col.items())

        scores = []
        for i in range(3):
            expected = outer[i] * tips[j] * (1 if i == j else inner[i] * inner[j])
            assert moment(i+1, 0) == expected
            k, l = [k for k in range(3) if k != i]
            scores.append(moment(0, i+1) * moment(k+1, l+1))
        assert scores.index(max(scores)) == j and scores.count(max(scores)) == 1
    results = []
    for first in (True, False):
        switches, tree = fixture(Q(1, 2), first)
        _, tables = laws(switches, lambda h: evaluate(tree, h))
        pairs = []
        for k in (1, 2):
            display = [[tables[k][i, j] for j in 'acd'] for i in 'acd']
            pair = multiply(multiply(em, display), list(zip(*em, strict=True)))
            assert multiply(multiply(left, pair), list(zip(*left, strict=True))) == display
            pairs.append(pair)
        results.append(pairs)
    assert results[0][0] == results[1][0] and results[0][1] != results[1][1]


def source_figure():
    """Choose lambda_i = i, x = 1, y = 2 in the edge labels of Figure S10."""
    unit, x, y = Q(9, 10), 1, 2
    fixed = {'A': ('*', 1), 'I': ('*', 2), 'D': ('I', 3), 'd': ('D', 4),
             'C': ('I', 10), 'c': ('C', 11), 'a': ('A', 12)}

    def switches_and_edges(first):
        if first:
            def graph(h):
                return {**fixed, 'U': (('D', 5), ('C', 9))[h[1]],
                        'V': (('A', 6), ('U', 8))[h[0]], 'b': ('V', 7)}
        else:
            def graph(h):
                return {**fixed, 'U': (('A', 6-x), ('D', 5+8-x))[h[1]],
                        'V': (('U', x+y), ('C', 8+9+y))[h[0]], 'b': ('V', 7-y)}
        switches, tree = fixture(Q(1, 2), first)
        return switches, tree, graph

    incoming = {'a': ('A', 6+7), 'c': ('C', 9+8+7), 'd': ('D', 5+8+7)}
    columns = tripod([unit**j for j in (1+2, 10, 3)], [unit**j for j in (12, 11, 4)],
                     [unit**j for _, j in incoming.values()])
    data = []
    for first in (True, False):
        switches, tree, graph = switches_and_edges(first)
        for h in states(switches):
            j = evaluate(tree, h)
            parents = graph(h)
            assert all(d > 0 for _, d in parents.values())
            obs, routes = observed(parents, 'bacd')
            assert obs == observed({**fixed, 'b': incoming[j]}, 'bacd')[0]
            # Mutate on the full selected graph, including the unused incoming choice.
            col = defaultdict(Q)
            for z, p in signs([Q(0)] + [unit**d for _, d in parents.values()]):
                flips = dict(zip(parents, z[1:], strict=True))
                pattern = tuple(z[0] * prod(flips[v] for _, v, _ in path) for path in routes.values())
                col[pattern] += p
            assert col == columns['acd'.index(j)]
        data.append(laws(switches, lambda h: observed(graph(h), 'bacd')[0]))
    (pi, a), (eta, b) = data
    assert pi == eta and len(pi) == 3 and a[1] == b[1] and a[2] != b[2]


def contrast_check(e, switches, tree):
    mass, joint = laws(switches, lambda h: evaluate(tree, h))
    symbols = list(e[0])
    letters = 'acd'
    pi = [mass[i] for i in letters]
    em = [[col[x] for col in e] for x in symbols]
    law = act(em, pi)

    def correlation(i, j):
        return sum(p * x[i+1] * x[j+1] for x, p in zip(symbols, law, strict=True))

    def statistic(i, x):
        j, k = [v for v in range(3) if i != v]
        return prod(x) + x[0] * (correlation(j, k) * x[i+1]
                                 - correlation(i, k) * x[j+1]
                                 - correlation(i, j) * x[k+1])

    score = [[statistic(i, x) for x in symbols] for i in range(3)]
    response = multiply(score, em)
    for i, row in enumerate(response):
        assert row[i] > 0 and all(v == 0 for j, v in enumerate(row) if i != j)
    mean = act(score, law)
    normalized = []
    for k in (1, 2):
        table = [[joint[k][i, j] for j in letters] for i in letters]
        pair = multiply(multiply(em, table), list(zip(*em, strict=True)))
        moments = multiply(multiply(score, pair), list(zip(*score, strict=True)))
        estimated = [[v / (mean[i]*mean[j]) for j, v in enumerate(row)]
                     for i, row in enumerate(moments)]
        assert estimated == [[v / (pi[i]*pi[j]) for j, v in enumerate(row)]
                             for i, row in enumerate(table)]
        normalized.append(estimated)
    return normalized


def sharp_examples():
    a = tripod([Q(2, 5)] * 3, [Q(3, 4)] * 3, [Q(1, 2)] * 3)
    b = tripod([Q(1, 7), Q(3, 4), Q(8, 9)], [Q(1, 2), Q(2, 3), Q(4, 5)],
               [Q(3, 8), Q(4, 5), Q(7, 13)])
    for rate in (Q(1, 2), Q(-1, 2), Q(-1, 5), Q(1, 10**6)):
        lags, tree = fixture(rate, True)
        left = contrast_check(a, lags, tree)
        lags, tree = fixture(rate, False)
        right = contrast_check(b, lags, tree)
        assert left != right
        if rate == Q(1, 2):
            assert left[0] == right[0] and left[1] != right[1]


def reference():
    switches, graph, leaves = stacked()
    k, unit = Q(3, 5), Q(4, 5)
    ratios = []
    for h in states(switches):
        parents = graph(h)
        obs, keyed = observed(parents, leaves)
        routes = {x: p for (x, _), p in keyed.items()}
        patterns = defaultdict(Q)
        for z, prob in signs([Q(0), k] + [unit**d for _, d in parents.values()]):
            flips = dict(zip(parents, z[2:], strict=True))
            values = tuple(z[0] * prod(flips[child] for _, child, _ in routes[x]) for x in leaves)
            patterns[(z[0] * z[1], *values)] += prob
        assert sum(patterns.values()) == 1 and min(patterns.values()) > 0

        def corr(i, j):
            return sum(p * z[i] * z[j] for z, p in patterns.items())

        for (x, dx), (y, dy), d in obs:
            i, j = leaves.index(x) + 1, leaves.index(y) + 1
            assert dx == distance(routes[x]) and corr(i, 0) == k * unit**dx
            assert corr(i, j) * unit**(2*d) == unit**(dx + dy)
            ratios.append(corr(i, 0) * corr(j, 0) / corr(i, j))
    assert max(ratios) == k*k


def main():
    hidden()
    sharp_examples()
    source_figure()
    verify_tripod([Q(1, 2)] * 3, [Q(1, 2)] * 3, [Q(1, 2)] * 3)
    verify_tripod([Q(99, 100), Q(1, 100), Q(1, 2)],
                  [Q(3, 7), Q(4, 5), Q(9, 10)], [Q(2, 7), Q(4, 9), Q(5, 6)])
    reference()
    print("Finite words, Figure S10 paths and signs, quartet inversion, site contrasts and reference moments pass.")


if __name__ == '__main__':
    main()
