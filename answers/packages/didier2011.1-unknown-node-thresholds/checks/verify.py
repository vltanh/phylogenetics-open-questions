"""Independent exact checks: enumerate labelings, not message recurrence."""
from fractions import Fraction as Q
from itertools import product
from random import Random
import json

from thresholds import PWL, compress, solve, states_at


def brute_lines(parent, observations):
    unknown = [i for i, x in enumerate(observations) if x is None]
    out = []
    for values in product((0, 1), repeat=len(unknown)):
        labels = list(observations)
        for i, val in zip(unknown, values):
            labels[i] = val
        a = sum(labels[parent[v]] == 0 and labels[v] == 1 for v in range(1, len(parent)))
        b = sum(labels[parent[v]] == 1 and labels[v] == 0 for v in range(1, len(parent)))
        out.append((a, b, labels))
    return out


def brute_states(lines, lam):
    scores = [a * lam.denominator + b * lam.numerator for a, b, _ in lines]
    optimum = min(scores)
    winners = [labels for (_, _, labels), val in zip(lines, scores) if val == optimum]
    return [{x[i] for x in winners} for i in range(len(winners[0]))]


def all_cells(lines):
    # Every change in the lower envelope occurs at an intersection of two lines.
    pairs = set((a, b) for a, b, labels in lines)
    knots = sorted({Q(c-a, b-d) for a, b in pairs for c, d in pairs
                    if b != d and Q(c-a, b-d) > 0})
    probes = set(knots)
    last = Q(0)
    for z in knots:
        probes.add((last + z) / 2)
        last = z
    probes.add(last + 1)
    return sorted(probes)


def check(parent, observations, counter, normalization=False):
    result = solve(parent, observations, keep_messages=True)
    lines = brute_lines(parent, observations)
    for lam in all_cells(lines):
        observed = states_at(result["theta"], lam)
        expected = brute_states(lines, lam)
        assert observed == expected, (parent, observations, lam, observed, expected)
        counter["parameter_cells"] += 1
    m = result["unknown_core"]
    assert result["scan_steps"] <= 48*m*m + 16*m
    if normalization:
        kernel = compress(parent, observations)
        for a, b, labels in lines:
            # Pruned assignments are first replaced by their exact zero-cost extension.
            ext = labels[:]
            for v in range(1, len(parent)):
                if not kernel.active[v]:
                    ext[v] = ext[parent[v]]
            for lam in (Q(1, 7), Q(1), Q(13, 4)):
                t = (lam-1)/(lam+1)
                original = sum((Q(1) if ext[parent[v]] == 0 else lam)
                               for v in range(1, len(parent)) if ext[parent[v]] != ext[v])
                core = Q(kernel.constant[0]) + t*kernel.constant[1]
                core += sum((kernel.a[i]+t*kernel.b[i])*ext[v]
                            for i,v in enumerate(kernel.unknown))
                core += sum(ext[kernel.unknown[i]] != ext[kernel.unknown[j]]
                            for i, adj in enumerate(kernel.adjacency) for j in adj if i<j)
                assert (lam+1)*core/2 == original
                counter["normalization_assignments"] += 1
    counter["trees_with_observations"] += 1


def main():
    counter = {"trees_with_observations": 0, "parameter_cells": 0,
               "normalization_assignments": 0, "pwl_checks": 0, "large_cases": 0}
    # Every parent-before-child tree and every observation pattern through 5 vertices.
    for n in range(1, 6):
        for rest in product(*(range(v) for v in range(1, n))):
            parent = [-1] + list(rest)
            for obs in product((None, 0, 1), repeat=n):
                check(parent, obs, counter, normalization=(n <= 3))
    rng = Random(201101)
    for n in range(6, 12):
        for _ in range(35):
            parent = [-1] + [rng.randrange(v) for v in range(1, n)]
            obs = [rng.choice((None, None, 0, 1)) for _ in range(n)]
            check(parent, obs, counter, normalization=True)
    # Unary intervals, entirely unobserved trees, known internal vertices, and high degree.
    special = [([-1, 0, 1], [0, None, 1]),
               ([-1, 0, 0, 1, 1, 2, 2], [None]*7),
               ([-1, 0, 0, 1, 1, 2, 2], [1,None,0,0,1,None,None])]
    for parent, obs in special:
        check(parent, obs, counter, normalization=True)
    assert solve([-1,0,1], [0,None,1])["lambda"][1] == (Q(0), None)
    # PWL operations checked by evaluating an independent direct expression at cells.
    for _ in range(400):
        f = PWL.affine(rng.randrange(-8,9), rng.randrange(9))
        g = PWL.affine(rng.randrange(-8,9), rng.randrange(9)).clipped()
        h = f.add(g).clipped()
        probes = sorted({Q(-1),Q(1),*f.breaks,*g.breaks,*h.breaks})
        probes += [(x+y)/2 for x,y in zip(probes,probes[1:])]
        for t in probes:
            assert h.value(t) == max(Q(-1),min(Q(1),f.value(t)+g.value(t)))
            counter["pwl_checks"] += 1
    # Hundreds of thousands of observed nodes collapse to one unknown variable.
    for n in (100, 1000, 10000, 100000):
        parent = [-1]+[0]*(n-1)
        obs = [None]+[i%2 for i in range(1,n)]
        result = solve(parent,obs)
        n1 = sum(obs[1:])
        n0 = n-1-n1
        expected = Q(n1,n0) if n0 else None
        assert result["lambda"][0] == (expected,expected)
        assert result["unknown_core"] == 1 and result["scan_steps"] <= 2
        counter["large_cases"] += 1
    # Long unknown chains have genuine two-threshold intervals; no recursion limit.
    for n in (100,1000):
        parent = [-1]+list(range(n-1))
        obs = [0]+[None]*(n-2)+[1]
        result = solve(parent,obs)
        assert all(x == (Q(0),None) for x in result["lambda"][1:-1])
        counter["large_cases"] += 1
    print(json.dumps(counter,indent=2))


if __name__ == "__main__":
    main()
