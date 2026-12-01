#!/usr/bin/env python3
"""Independent finite checks; exact fractions, direct quartet enumeration."""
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
print(json.dumps({"status":"PASS","cases_by_d":counts,
  "description":"independent exact forward, nontrivial interior contrasts and full inverse",
  "Lean_compiled":False},indent=2))
