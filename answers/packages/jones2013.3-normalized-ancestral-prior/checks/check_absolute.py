"""Compare age scoring to enumeration of every event index on small samples."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import accumulate
from math import comb, exp, factorial, isclose, prod

from absolute import beast_weights, height_log_density, normalizer
from prior import graph_from_history, history_from_graph, marking_multiplicity, unmarked_key


def paths(d, t):
    if (d, t) == (1, 0):
        yield ()
        return
    for typ, n, i, j in [('H', t, d+2, t-1), ('D', comb(d, 2), d-1, t),
                          ('T', comb(t, 2), d, t-1)]:
        for k in range(n):
            for tail in paths(i, j):
                yield ((typ, k),) + tail


def test(d, t):
    weights = [F(7, 13)**h for h in range(t+1)]
    base = normalizer(d, t, weights)
    totals = Counter()
    groups = defaultdict(list)
    for history in paths(d, t):
        h = sum(k == "H" for k, _ in history)
        m = len(history)
        assert m == d + t + 2*h - 1
        graph = graph_from_history(d, t, history)
        assert history_from_graph(d, t, graph) == history
        groups[unmarked_key(graph)].append((history, graph))
        totals[h] += F(1, factorial(m))
    assert set(totals) == (set(range(1, t+1)) if t else {0})
    assert sum(weights[h]*x for h, x in totals.items()) == base
    for h in range(t+1):
        assert normalizer(d, t, [int(i == h) for i in range(t+1)]) == totals[h]
    integrated = F(0)
    for lifts in groups.values():
        history, graph = lifts[0]
        m = len(history)
        h = sum(k == "H" for k, _ in history)
        assert all(marking_multiplicity(g) == len(lifts) for _, g in lifts)
        integrated += weights[h] * len(lifts) / factorial(m) / base
        gaps = [i / 11 for i in range(1, m+1)]
        ages = list(accumulate(gaps))
        r = 0.75
        direct = float(weights[h] / base) * prod(r * exp(-r * a) for a in ages)
        by_gaps = prod((m-i)*r*exp(-(m-i)*r*x) for i, x in enumerate(gaps))
        assert isclose(direct, by_gaps * float(weights[h] / base) / factorial(m))
        for forget in (False, True):
            score = height_log_density(d, t, history, ages, r, weights, unmarked=forget)
            assert isclose(exp(score), direct * (len(lifts) if forget else 1))
    assert integrated == 1


if __name__ == "__main__":
    for d, t in [(1, 0), (3, 0), (0, 1), (0, 2), (1, 1), (2, 1), (1, 2), (2, 2)]:
        test(d, t)
    assert beast_weights(4, 2) == [1, 1/14, 1/196]
    assert normalizer(0, 1, [0, 1]) == F(1, 2)
    for args in [(0, 0, [1]), (1, 0, []), (2, 1, [0, -1])]:
        try:
            normalizer(*args)
        except ValueError:
            continue
        raise AssertionError(args)
    print("Absolute-age scores, orientations, dimensions and count masses passed.")
