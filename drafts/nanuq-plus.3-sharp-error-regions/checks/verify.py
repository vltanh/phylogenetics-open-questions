#!/usr/bin/env python3
"""Independent exact interval/flow and 4-cycle regressions; no Lean invocation."""
from fractions import Fraction as F
from itertools import product
from error_regions import (apply_channel, probability, interval_witness,
                          tree_thresholds, margins, box_attainer,
                          cycle_witness, cycle_law)

counts = dict(interval=0, channels=0, boxes=0, cycles=0, thresholds=0)


def simplex(d):
    for a in range(d+1):
        for b in range(d+1-a):
            yield (F(a,d), F(b,d), F(d-a-b,d))


def independent_interval(q,e,i,L,U):
    # Eliminate t directly from the three linear survival inequalities.
    if e == 1:
        return True
    k = 1-e
    j,h = [v for v in range(3) if v != i]
    lower = max(L, (k-q[i])/(2*k))
    upper = min(U, q[j]/k, q[h]/k)
    return lower <= upper


for q in simplex(12):
    assert min(tree_thresholds(q)) == margins(q)["tree"]
    counts["thresholds"] += 1
    for e,i,(L,U) in product([F(j,6) for j in range(7)],range(3),
                            [(F(0),F(1,3)),(F(0),F(1,2)),(F(1,12),F(1,4)),(F(1,5),F(1,5))]):
        witness = interval_witness(q,e,i,L,U)
        assert (witness is not None) == independent_interval(q,e,i,L,U)
        counts["interval"] += 1
        if witness:
            p,M = witness["true"],witness["channel"]
            assert probability(p)==p
            assert L <= witness["minor_probability"] <= U
            assert all(min(row)>=0 and sum(row)==1 for row in M)
            assert all(M[j][j]>=1-e for j in range(3))
            assert apply_channel(p,M)==q
            counts["channels"] += 1
    for eta,kind in product([F(0),F(1,100),F(1,12),F(1,2)],("tree","cut")):
        z=box_attainer(q,eta,kind)
        assert probability(z)==z
        assert max(abs(z[j]-q[j]) for j in range(3))<=eta
        assert margins(z)[kind]==max(F(0),margins(q)[kind]-2*eta)
        counts["boxes"]+=1
    cw=cycle_witness(q)
    if cw:
        assert all(0<cw[s]<1 for s in ("gamma","survival_a","survival_b"))
        assert cycle_law(cw["gamma"],cw["survival_a"],cw["survival_b"])==tuple(q[i] for i in cw["coordinate_order"])
        counts["cycles"]+=1

# Complete grid-to-grid box lower bounds use independently sorted margins.
grid=list(simplex(12))
for q,z in product(grid,grid):
    eta=max(abs(q[j]-z[j]) for j in range(3))
    for kind in ("tree","cut"):
        assert margins(z)[kind]>=max(F(0),margins(q)[kind]-2*eta)
        counts["boxes"]+=1

q=(F(1,2),F(3,10),F(1,5))
w=interval_witness(q,F(1,10))
assert w["true"]==(F(5,9),F(2,9),F(2,9))
assert cycle_law(F(2,5),F(1,2),F(3,4))==q
assert interval_witness(q,F(99,1000)) is None
print(counts)
