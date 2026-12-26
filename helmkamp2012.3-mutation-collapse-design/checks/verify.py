#!/usr/bin/env python3
"""Independent exact checks; no simulation and no Lean compilation."""
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from pathlib import Path
import importlib.util
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("design", ROOT / "prototype/design.py")
mod = importlib.util.module_from_spec(spec)
sys.modules["design"] = mod
spec.loader.exec_module(mod)


def independent_q(p, k):
    # Closed binomial moment sum, independent of the positive recurrence.
    return sum((F(comb(k, j)) * p.b**(k-j) * p.c**j / (1+p.lam*j)
                for j in range(k+1)), F(0))


def independent_polynomial_integral(p, k):
    # Integer lambda only: literal polynomial multiplication and integration.
    assert p.lam.denominator == 1
    lam = int(p.lam)
    coeff = {0: F(1)}
    for _ in range(k):
        out = {}
        for j, value in coeff.items():
            out[j] = out.get(j, F(0)) + p.b * value
            out[j+lam] = out.get(j+lam, F(0)) + p.c * value
        coeff = out
    return sum((a / (j+1) for j, a in coeff.items()), F(0))


def exact_dp(channels, budget):
    # Standard full allocation DP, independent of greedy gain ordering.
    dp = {0: F(1)}
    for p in channels:
        new = {}
        for used, value in dp.items():
            for k in range(1, budget-used+1):
                candidate = value * (1-independent_q(p, k))
                new[used+k] = max(new.get(used+k, F(0)), candidate)
        dp = new
    return 1-dp[budget]


def compositions(total, count):
    if count == 1:
        if total >= 1:
            yield (total,)
        return
    for k in range(1, total-count+2):
        for tail in compositions(total-k, count-1):
            yield (k, *tail)


def main():
    counts = {"recurrence_values": 0, "literal_integrals": 0, "kernel_bounds": 0,
              "allocation_dp": 0, "exhaustive_allocations": 0,
              "indicator_laws": 0, "balanced_designs": 0, "tampered_certificates": 0}
    channels = [mod.Channel(b,c,lam)
                for b in (F(0),F(1,4),F(1,2))
                for c in (F(1,8),F(1,4),F(1,2)) if b+c <= 1
                for lam in (F(1,3),F(1),F(2),F(5))]
    for p in channels:
        table = p.table(40)
        for k in range(41):
            q = independent_q(p,k)
            assert q == table[k]
            counts["recurrence_values"] += 1
            assert 0 <= q <= 1
            s = p.b+p.c
            lo = s**k / ((k+1)*max(F(1),p.lam))
            hi = s**(k+1) / (p.c*(k+1)*min(F(1),p.lam))
            assert lo <= q <= hi
            counts["kernel_bounds"] += 1
            if p.lam.denominator == 1 and k <= 14:
                assert q == independent_polynomial_integral(p,k)
                counts["literal_integrals"] += 1
        for k in range(38):
            assert table[k] >= table[k+1]
            assert table[k]-table[k+1] >= table[k+1]-table[k+2]
        for k in range(1,39):
            assert (1-table[k+1])**2 >= (1-table[k])*(1-table[k+2])
    base = [mod.Channel(F(1,4),F(1,8),F(1,3)),
            mod.Channel(F(1,4),F(1,2),F(2)),
            mod.Channel(F(1,4),F(3,4),F(1)),
            mod.Channel(F(0),F(1,2),F(3)),
            mod.Channel(F(1,2),F(1,4),F(4))]
    for m in range(1,5):
        for selectors in product(range(len(base)), repeat=m):
            # Keep different orders, ties, non-JC channels, and tau=0 boundary.
            if sum(selectors) % 4:
                continue
            ps = [base[i] for i in selectors]
            for budget in range(m,m+7):
                ans = mod.optimize(ps,budget)
                actual = F(ans["risk"])
                assert actual == exact_dp(ps,budget)
                assert sum(ans["lengths"]) == budget
                assert ans["selected_domination_verified"]
                counts["allocation_dp"] += 1
                if m <= 3 and budget <= 9:
                    for ks in compositions(budget,m):
                        other = 1-prod(1-independent_q(p,k) for p,k in zip(ps,ks))
                        assert actual <= other
                        counts["exhaustive_allocations"] += 1
    for p in base:
        for m in range(2,7):
            for budget in range(m,m+19):
                ans = mod.optimize([p]*m,budget)
                ks=ans["lengths"]
                assert max(ks)-min(ks) <= 1
                counts["balanced_designs"] += 1
    for m in range(1,8):
        qs=[independent_q(base[i % len(base)],i+1) for i in range(m)]
        weights = [(bits,prod(q if bit else 1-q for q,bit in zip(qs,bits)))
                   for bits in product((False,True),repeat=m)]
        assert sum(w for _,w in weights)==1
        failure=sum(w for bits,w in weights if any(bits))
        exposure=sum(qs,F(0))
        assert failure==1-prod(1-q for q in qs)
        assert exposure/(1+exposure) <= failure <= exposure
        counts["indicator_laws"] += 1
    for p in base:
        for k in range(4,14):
            bad=mod.allocation_certificate([p,p],[1,k])
            assert not bad["selected_domination_verified"]
            counts["tampered_certificates"] += 1
    boundary_example=mod.optimize(base[:3],30)
    paper_channels = base[:2] + [mod.Channel(F(1,4),F(2,3),F(1))]
    paper_example=mod.optimize(paper_channels,30)
    assert paper_example["lengths"] == [6,8,16]
    assert F(paper_example["risk"]) == exact_dp(paper_channels,30)
    paper_equal_risk = 1-prod(1-independent_q(p,10) for p in paper_channels)
    result={"status":"passed", "counts":counts,
            "boundary_example":boundary_example,
            "paper_channels":[[str(p.b),str(p.c),str(p.lam)] for p in paper_channels],
            "paper_example":paper_example,
            "paper_equal_allocation_risk":str(paper_equal_risk),
            "paper_equal_allocation_risk_decimal":float(paper_equal_risk),
            "arithmetic":"fractions.Fraction; exact rational", "lean_compiled":False}
    (ROOT/"checks/results.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
