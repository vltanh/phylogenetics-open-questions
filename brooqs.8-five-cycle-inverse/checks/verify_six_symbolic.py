#!/usr/bin/env python3
"""Independent symbolic bridge between the 15 quartet sum and nine formulas."""
import sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"code"))
from six_cycle import from_quartets,contrasts,formula
g,x1,x2,x3,x4=sp.symbols("g x1 x2 x3 x4")
F=from_quartets(g,x1,x2,x3,x4)
P=contrasts(F)
Q=formula(g,x1,x2,x3,x4)
for name in P:
    assert sp.expand(P[name]-Q[name])==0,name
for i in range(6):
    assert sp.simplify(sum(F.row(i))-10)==0
print("PASS: all nine symbolic contrasts and six row sums from literal quartet enumeration.")
