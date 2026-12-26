#!/usr/bin/env python3
"""Independent finite checks with exact fractions, direct quartet enumeration."""
from fractions import Fraction as Q
from random import Random
from itertools import product
from math import comb
import sys,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"code"))
from general_cycle import inverse,forward,delta
from large_cycle_formulas import check_formulas

rng=Random(74127)
values=[Q(1,8),Q(1,4),Q(1,2),Q(3,4),Q(7,8)]
counts={}
for d in range(7,21):
    if d==7:examples=product(values[1:4],repeat=d-1)
    else:
        n=25 if d<=14 else 6
        examples=([rng.choice(values) for _ in range(d-1)] for _ in range(n))
    count=0
    for p in examples:
        g,e=p[0],list(p[1:])
        F=forward(g,e)
        assert len(F)==d and all(sum(row)==comb(d-1,3) for row in F)
        assert inverse(F)==(g,e),(d,p)
        check_formulas(g,e,F,delta)
        count+=1
    counts[d]=count
from general_cycle import cyclic_order, recover_unordered
for d in range(5, 19):
    for trial in range(4):
        g = rng.choice(values)
        e = [rng.choice(values) for _ in range(d-2)]
        if d == 6 and trial == 0:
            e[1:3] = [Q(1,2), Q(3,8)]
        F = forward(g,e)
        margins = [delta(F,0,k) for k in range(2,d-1)]
        margins.extend(delta(F,k,d-1) for k in range(1,d-2))
        delta_min = min(margins)
        eta = min(F[i][j]-F[1][d-1] for i in range(d)
                  for j in range(i+1,d) if (i,j) != (1,d-1))
        assert delta_min > 0 and eta > 0
        eps = min(delta_min/9, eta/3)
        permutation = list(range(d))
        rng.shuffle(permutation)
        matrix = [[F[i][j] for j in permutation] for i in permutation]
        first = permutation.index(1) < permutation.index(d-1)
        expected = [permutation.index(0)]
        expected += [permutation.index(i) for i in
                     (range(1,d) if first else range(d-1,0,-1))]
        ans = recover_unordered(matrix)
        assert ans and ans[0] == expected, (d, trial, ans, expected)
        assert ans[1] == (g if first else 1-g)
        assert list(ans[2]) == (e if first else e[::-1])
        noisy = [line.copy() for line in matrix]
        for i in range(d):
            for j in range(i+1,d):
                noisy[i][j] += rng.choice([-eps, eps])
                noisy[j][i] = noisy[i][j]
        assert cyclic_order(noisy) == expected
        assert recover_unordered(noisy) is None
        counts["permuted_exact_and_order_noise"] = counts.get("permuted_exact_and_order_noise",0)+1
assert cyclic_order([[Q(0)]*6 for _ in range(6)]) is None

print(json.dumps({"status":"PASS","cases_by_d":counts,
  "description":"independent exact forward, nontrivial interior contrasts and full inverse"},indent=2))
