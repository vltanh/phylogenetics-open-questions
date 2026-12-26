#!/usr/bin/env python3
"""Independent exact finite checks; no Lean compiler is invoked."""
import hashlib
import json
import random
import time
from itertools import combinations, product
from pathlib import Path
from algorithm import approximate, compatible, resolves, normalize, check_reduction, sharp_family, decision_kernel

ROOT = Path(__file__).resolve().parents[1]

def mixture(a,b):
    return tuple(x if x==y else 2 for x,y in zip(a,b))

def solution_bank(m):
    rows = list(product(range(2),repeat=m))
    bank = []
    for mask in range(1,1<<len(rows)):
        H = tuple(rows[i] for i in range(len(rows)) if mask>>i&1)
        if compatible(H):
            generated = frozenset(mixture(a,b) for a in H for b in H)
            bank.append((len(H), generated, H))
    return bank

def run():
    started = time.monotonic()
    banks = [solution_bank(m) for m in range(4)]
    matrices = feasible = infeasible = kernel_budgets = 0
    worst = (0,None)
    for m in range(4):
        genotypes = list(product(range(3),repeat=m))
        for n in range(1,min(3,len(genotypes))+1):
            for G in combinations(genotypes,n):
                matrices += 1
                possible = [h for h,C,H in banks[m] if set(G)<=C]
                for budget in range(6):
                    kernel_budgets += 1
                    expected = bool(possible) and min(possible)<=budget
                    K = decision_kernel(G,budget)
                    if K['status'] in ('yes','no'):
                        observed = K['status']=='yes'
                    else:
                        KR = K['genotypes']
                        kd = len(KR[0]) if KR else 0
                        solutions = [h for h,C,H in banks[kd] if set(KR)<=C]
                        observed = bool(solutions) and min(solutions)<=budget
                        assert len(KR)<=budget**2 and kd<=2*budget-3
                        assert K['entries']<=budget**2*(2*budget-3)
                    assert expected==observed, ('kernel',G,budget,K)
                answer = approximate(G)
                if not possible:
                    infeasible += 1
                    assert answer is None, ('false feasible', G, answer)
                    continue
                feasible += 1
                optimum = min(possible)
                assert answer is not None, ('false infeasible',G)
                H = answer['haplotypes']
                assert compatible(H) and resolves(G,H)
                R,mapping,d = normalize(G)
                check_reduction(G,R,mapping,d)
                reduced_possible = [h for h,C,K in banks[d] if set(R)<=C]
                assert min(reduced_possible)==optimum
                assert max(reduced_possible)<=d+1
                assert max(reduced_possible)<=max(1,2*optimum-2)
                assert len(H)<=max(1,2*optimum-2)
                assert answer['lower_bound']<=optimum
                if optimum>=2:
                    assert d<=2*optimum-3
                    assert len(set(R))<=optimum**2
                else:
                    assert d==0 and len(H)==1
                ratio = max(reduced_possible)/optimum
                if ratio>worst[0]:
                    worst = (ratio, {'genotypes':G,'reduced':R,'optimum':optimum,
                                     'largest_feasible_reduced':max(reduced_possible)})
    assert approximate([])['haplotypes']==[]
    structural = 0
    for m in range(5):
        bank = banks[m] if m<4 else solution_bank(m)
        for h,C,H in bank:
            structural += 1
            assert h<=m+1
            root = H[0]
            supports = {frozenset(i for i,x in enumerate(H) if x[j]!=root[j])
                        for j in range(m)} - {frozenset()}
            assert all(A<=B or B<=A or not A&B for A in supports for B in supports)
            if h>=2:
                assert len(supports)<=2*h-3
            R,_,d = normalize(sorted(C))
            if h>=2:
                assert d<=2*h-3
    # Exhaust every laminar family of nonempty subsets on up to four points.
    laminar = 0
    for n in range(1,5):
        subsets = [frozenset(i for i in range(n) if mask>>i&1)
                   for mask in range(1,1<<n)]
        for mask in range(1<<len(subsets)):
            F = [subsets[i] for i in range(len(subsets)) if mask>>i&1]
            if all(A<=B or B<=A or not A&B for A in F for B in F):
                laminar += 1
                assert len(F)<=2*n-1
    sharp = []
    for r in range(2,51):
        G,good,bad = sharp_family(r)
        # The column lower bound certifies exact optimality of the good solution.
        d = normalize(G)[2]
        assert (d+4)//2 == len(good)
        assert len(bad)==d+1==2*len(good)-2
        sharp.append({'r':r,'columns':d,'optimum':len(good),
                      'alternative':len(bad),'ratio':len(bad)/len(good)})
    rng = random.Random(2008007)
    randomized = 0
    for _ in range(100):
        # Prefix haplotypes form a compatible chain.  Random pairs provide
        # feasible instances; random duplicate/complement/constant expansion
        # stresses the normalization bridge.
        m = rng.randint(1,30)
        H = [tuple(int(j<i) for j in range(m)) for i in range(m+1)]
        G = [mixture(rng.choice(H),rng.choice(H)) for _ in range(rng.randint(1,30))]
        mapping = [(rng.randrange(m),rng.randrange(2)) for _ in range(rng.randint(1,60))]
        expanded = [tuple(g[j] if g[j]==2 or not e else 1-g[j] for j,e in mapping)+(0,1)
                    for g in G]
        out = approximate(expanded)
        assert out is not None and compatible(out['haplotypes']) and resolves(expanded,out['haplotypes'])
        randomized += 1
    report = {
        'status':'pass','exhaustive_matrices':matrices,'feasible':feasible,'infeasible':infeasible,
        'scope':'all distinct genotype sets with 0–3 columns and 1–3 rows; all haplotype subsets used for exact optima',
        'compatible_row_families_through_4_columns':structural,
        'laminar_families_through_4_points':laminar,
        'randomized_expansion_cases':randomized,
        'exact_kernel_budget_checks':kernel_budgets,
        'sharpness_parameters':list(range(2,51)),
        'sharpness_last':sharp[-1],
        'worst_small_arbitrary_backend_ratio':worst,
        'algorithm_sha256':hashlib.sha256((ROOT/'checks/algorithm.py').read_bytes()).hexdigest(),
        'elapsed_seconds':round(time.monotonic()-started,3),
        'lean_compiled':False,
        'verification_boundary':'Finite checks support implementation and mathematical review; they are not a Lean kernel check or a proof for all inputs.'
    }
    (ROOT/'checks/verification-results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__':
    run()
