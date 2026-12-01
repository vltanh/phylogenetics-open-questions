#!/usr/bin/env python3
"""Independent exact checks on literal observed trees, all vertex labels allowed.

No support-function recurrence from the proof is used in the optimizer. Each
edge contributes one of the four original transition counts. The maximizing
counts' coordinatewise minima and maxima are propagated, so equality of those
bounds certifies uniqueness of the count vector even when labelings tie.
"""
from fractions import Fraction as Q
import argparse
import json
from pathlib import Path

LEAF = ()

def fork(a, b):
    return (a, b)

def even_gadget(j):
    t = LEAF
    for _ in range(j):
        t = fork(fork(t, LEAF), fork(LEAF, LEAF))
    return t

def odd_gadget(j):
    return fork(even_gadget(j), even_gadget(j))

def skeleton(k):
    assert k >= 1
    forcing = odd_gadget(k + 1)
    gs = [fork(even_gadget(j), forcing) for j in range(1, k + 1)]
    t = gs[0]
    for g in gs[1:]:
        t = fork(t, g)
    return t

def complete(t):
    return fork(LEAF, LEAF) if not t else fork(complete(t[0]), complete(t[1]))

def flatten(t):
    children = []
    def go(a):
        v = len(children)
        children.append([])
        for b in a:
            children[v].append(go(b))
        return v
    go(t)
    assert all(len(c) in (0, 2) for c in children)
    return children

def add(a, b):
    return tuple(x + y for x, y in zip(a, b))

def edge(p, q):
    out = [0, 0, 0, 0]
    out[2 * p + q] = 1
    return tuple(out)

def union_best(options):
    score = max(v for v, _, _ in options)
    opts = [(lo, hi) for v, lo, hi in options if v == score]
    low = tuple(min(x[0][i] for x in opts) for i in range(4))
    high = tuple(max(x[1][i] for x in opts) for i in range(4))
    return score, low, high

def optimize(children, weights):
    zero = (0, 0, 0, 0)
    states = [None] * len(children)
    for v in range(len(children) - 1, -1, -1):
        states[v] = []
        for p in range(2):
            val, lo, hi = Q(0), zero, zero
            for c in children[v]:
                choices = []
                for q in range(2):
                    e = edge(p, q)
                    cv, cl, ch = states[c][q]
                    choices.append((cv + weights[2 * p + q], add(cl, e), add(ch, e)))
                cv, cl, ch = union_best(choices)
                val += cv
                lo, hi = add(lo, cl), add(hi, ch)
            states[v].append((val, lo, hi))
    return union_best(states[0])

def expected(k, q):
    A = 5 * k * k + 6 * k + k // 2
    loss = int(k % 2 == 0)
    L = 15 * k * k + 21 * k
    return L + A * (3 - q) - loss + sum(max(Q(0), 1 - (2*j+1)*q) for j in range(1,k+1))

def profile(k, r):
    A = 5*k*k + 6*k + k//2
    loss = int(k % 2 == 0)
    L = 15*k*k + 21*k
    N = L - 1
    c = A + r*(r+2)
    d = 3*A-loss+r
    return N-1-d, L+d-2*c, 2*c, 0

def main(max_k):
    checks = 0
    vertices = 0
    largest = 0
    rows = []
    for k in range(1, max_k+1):
        children = flatten(complete(skeleton(k)))
        n = len(children)
        assert n == 30*k*k+42*k-1
        assert sum(not c for c in children) == 15*k*k+21*k
        samples = [(Q(1, 2*r+2), r) for r in range(k+1)]
        samples += [(Q(1, 2*j+1), None) for j in range(k+2)]
        actual_profiles = []
        for q, r in samples:
            weights = (Q(0), Q(1), 1-q/2, Q(-n))
            value, low, high = optimize(children, weights)
            assert value == expected(k, q), (k, q, value, expected(k,q))
            assert low[3] == high[3] == 0
            if r is not None:
                assert low == high == profile(k,r), (k,r,low,high,profile(k,r))
                assert sum(low) == n-1
                actual_profiles.append(low)
                vertices += 1
            checks += 1
        assert len(set(actual_profiles)) == k+1
        largest = max(largest, n)
        rows.append({'k':k, 'tree_vertices':n, 'unique_exposed_profiles':k+1})
    result = {
      'status':'passed', 'arithmetic':'exact fractions and integer transition counts',
      'max_k':max_k, 'parameter_checks':checks, 'unique_profile_checks':vertices,
      'largest_actual_tree_vertices':largest, 'all_vertex_labelings_allowed':True,
      'finite_11_penalty':'minus the number of vertices',
      'rows':rows, 'lean_compiled_by_this_check':False,
    }
    print(json.dumps(result,indent=2))
    return result

if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--max-k',type=int,default=12)
    p.add_argument('--output',type=Path)
    a=p.parse_args()
    result=main(a.max_k)
    if a.output:
        a.output.write_text(json.dumps(result,indent=2)+'\n')
