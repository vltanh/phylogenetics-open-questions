#!/usr/bin/env python3
"""Independent exact checks of the graph law, ascertainment and adaptive calibration.
Only the Python standard library is needed. These checks do not run Lean.
"""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from calibrate import binomial_tail, critical_gap, calibrate

BITS = tuple(product((0, 1), repeat=4))
CORNERS = tuple(product((0, 1), repeat=5))
# Vertex 4 is the left internal root; vertex 5 is the other internal vertex.
EDGES = ((4, 0), (4, 1), (4, 5), (5, 2), (5, 3))


def stationary(p, state):
    return p if state else 1 - p


def transition(p, retain, parent, child):
    return retain * (parent == child) + (1 - retain) * stationary(p, child)


def markov_law(p, retains):
    result = {}
    for x in BITS:
        value = F(0)
        for left, right in product((0, 1), repeat=2):
            states = x + (left, right)
            mass = stationary(p, left)
            for retain, (a, b) in zip(retains, EDGES):
                mass *= transition(p, retain, states[a], states[b])
            value += mass
        result[x] = value
    return result


def cluster_law(p, keeps):
    """Independent implementation using connected components of the actual six-vertex graph."""
    parent = list(range(6))

    def find(v):
        while parent[v] != v:
            v = parent[v]
        return v

    for keep, (a, b) in zip(keeps, EDGES):
        if keep:
            parent[find(a)] = find(b)
    components = sorted(set(find(v) for v in range(6)))
    result = {x: F(0) for x in BITS}
    for assignment in product((0, 1), repeat=len(components)):
        state = dict(zip(components, assignment))
        probability = F(1)
        for value in assignment:
            probability *= stationary(p, value)
        x = tuple(state[find(v)] for v in range(4))
        result[x] += probability
    return result


def split(x):
    if x[0] == x[1] and x[2] == x[3] and x[0] != x[2]:
        return 0
    if x[0] == x[2] and x[1] == x[3] and x[0] != x[1]:
        return 1
    if x[0] == x[3] and x[1] == x[2] and x[0] != x[1]:
        return 2
    return None


def parsimony(x, which):
    order = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))[which]
    states = tuple(x[j] for j in order)
    return min(sum((states + (left, right))[a] != (states + (left, right))[b]
                   for a, b in EDGES)
               for left, right in product((0, 1), repeat=2))


def ascertained_summary(law):
    mass = sum(v for x, v in law.items() if len(set(x)) > 1)
    if not mass:
        return None
    counts = [sum(v for x, v in law.items() if split(x) == t) / mass for t in range(3)]
    return (1 - sum(counts), *counts)


def adaptive_value(laws, n, threshold):
    """Bellman maximization over all history-dependent choices from a finite corner family."""
    @lru_cache(None)
    def value(remaining, true, alt_a, alt_b):
        if remaining == 0:
            return F((alt_a >= true + threshold and alt_a >= alt_b + threshold) or
                     (alt_b >= true + threshold and alt_b >= alt_a + threshold))
        future = (value(remaining - 1, true, alt_a, alt_b),
                  value(remaining - 1, true + 1, alt_a, alt_b),
                  value(remaining - 1, true, alt_a + 1, alt_b),
                  value(remaining - 1, true, alt_a, alt_b + 1))
        return max(sum(p * v for p, v in zip(law, future)) for law in laws)
    return value(n, 0, 0, 0)


def main():
    summaries = set()
    graph_checks = 0
    classes = {}
    for p in (F(1, 7), F(1, 2), F(6, 7)):
        u = p * (1 - p)
        for keeps in CORNERS:
            direct = markov_law(p, keeps)
            assert direct == cluster_law(p, keeps)
            assert sum(direct.values()) == 1
            assert min(direct.values()) >= 0
            v = sum(q for x, q in direct.items() if len(set(x)) > 1)
            w = sum(q for x, q in direct.items() if split(x) in (1, 2))
            assert 3 * w <= v
            if p == F(1, 7):
                forms = ((F(0), F(0)), (2*u, F(0)), (3*u, F(0)),
                         (3*u, u), (2*u*(2-u), 4*u*u))
                j = forms.index((v, w))
                classes[j] = classes.get(j, 0) + 1
            summary = ascertained_summary(direct)
            if summary is not None:
                summaries.add(summary)
            graph_checks += 1
    assert [classes[j] for j in range(5)] == [1, 5, 8, 4, 14]

    # Validate the multi-affine expansion away from the corners using a separate graph construction.
    mixture_checks = 0
    for p in (F(1, 7), F(1, 2), F(6, 7)):
        retains = tuple(F(j, j+2) for j in range(1, 6))
        direct = markov_law(p, retains)
        mixed = {x: F(0) for x in BITS}
        for corner in CORNERS:
            weight = F(1)
            for r, keep in zip(retains, corner):
                weight *= r if keep else 1-r
            for x, q in cluster_law(p, corner).items():
                mixed[x] += weight*q
        assert direct == mixed
        summary = ascertained_summary(direct)
        assert summary[2] + summary[3] <= F(1, 3)
        mixture_checks += 1

    for x in BITS:
        scores = [parsimony(x, t) for t in range(3)]
        identities = [scores[t] + (split(x) == t) for t in range(3)]
        assert len(set(identities)) == 1

    # An actual worst-case stationary model; no true or second-wrong support survives.
    worst = ascertained_summary(markov_law(F(1, 2), (1, 0, 1, 1, 0)))
    assert worst == (F(2, 3), F(0), F(1, 3), F(0))
    adaptive_checks = 0
    for n in range(1, 7):
        for threshold in range(1, n+2):
            assert adaptive_value(tuple(summaries), n, threshold) == binomial_tail(n, threshold)
            adaptive_checks += 1

    # Exact binomial recursion, calibration, and impossibility of marginal-only reasoning.
    for n in range(20):
        for k in range(n+3):
            if k > 0:
                assert binomial_tail(n+1, k) == (binomial_tail(n, k-1) + 2*binomial_tail(n, k))/3
        c = critical_gap(n, F(1,20))
        assert binomial_tail(n,c) <= F(1,20)
        assert c == 0 or binomial_tail(n,c-1) > F(1,20)
    assert F(1,3) > binomial_tail(3,3)
    assert calibrate(3, (0,3,0), F(1,20))["declare_winner"]
    print(f"PASS: {graph_checks} actual-graph corner laws; classes [1,5,8,4,14].")
    print(f"PASS: {mixture_checks} interior mixtures; all 16 parsimony patterns.")
    print(f"PASS: {adaptive_checks} exact adaptive Bellman calibrations; binomial/CLI checks.")
    print("Lean compilation, Comparator and kernel checking were not performed.")


if __name__ == "__main__":
    main()
