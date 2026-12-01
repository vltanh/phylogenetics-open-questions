#!/usr/bin/env python3
"""Independent exact checks for the completed clock-CFN composite ML extension."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import importlib.util
import json
import random

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location("pool",ROOT/"pool.py")
pool=importlib.util.module_from_spec(spec);spec.loader.exec_module(pool)
rng=random.Random(20100329)


def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for x in range(n+1):
            for tail in compositions(n-x,k-1):
                yield (x,)+tail


def pruning_checks():
    checked=0
    def transition(r,x,y):
        return (1+r)/2 if x==y else (1-r)/2
    for a,b in product([F(i,4) for i in range(5)],repeat=2):
        p={}
        for x,y,z in product((0,1),repeat=3):
            p[x,y,z]=sum((F(1,2)*transition(b,r,v)*transition(a,v,x)*transition(a,v,y)*transition(a*b,r,z)
                          for r,v in product((0,1),repeat=2)),F(0))
        assert sum(p.values())==1 and min(p.values())>=0
        orbits=[p[0,0,0]+p[1,1,1],p[0,0,1]+p[1,1,0],p[0,1,0]+p[1,0,1],p[0,1,1]+p[1,0,0]]
        x,y=a*a,(a*b)**2
        assert orbits==[(1+x+2*y)/4,(1+x-2*y)/4,(1-x)/4,(1-x)/4]
        checked+=1
    return checked


def global_fit_checks():
    # These grid distributions are generated from the complete closed ordered
    # model independently of the fit's block-pooling implementation.
    grid=[]
    for A,B,C in product(range(21),repeat=3):
        if A+B+2*C==20 and A>=B>=C:
            grid.append(tuple(F(x,20) for x in (A,B,C,C)))
    scenarios=comparisons=0
    for counts in compositions(10,4):
        p=[F(n,10) for n in counts]
        audited=pool.clock_ml(table_from_orbits(p),audit=True)
        assert set(audited["winning_sister_orbits"]) <= set(audited["audit"]["exact_profile_maximizers"])
        for sister in (1,2,3):
            other=[i for i in (1,2,3) if i!=sister]
            q=(p[0],p[sister],p[other[0]],p[other[1]])
            A,B,C=pool.clock_fit(*q)
            assert A>=B>=C>=0 and A+B+2*C==1
            fitted=pool.powered_likelihood(q,(A,B,C,C),10)
            assert fitted>0
            for candidate in grid:
                assert fitted>=pool.powered_likelihood(q,candidate,10)
                comparisons+=1
            scenarios+=1
    return {"count_topology_cases":scenarios,"exact_global_grid_comparisons":comparisons}


def table_from_orbits(q):
    words=(("000","111"),("001","110"),("010","101"),("011","100"))
    return {word:mass/2 for mass,pair in zip(q,words) for word in pair}


def recovery_checks():
    cases=0
    for i in range(2,10):
        for j in range(1,i):
            x,y=F(i,10),F(j,10)
            p=[(1+x+2*y)/4,(1+x-2*y)/4,(1-x)/4,(1-x)/4]
            result=pool.clock_ml(table_from_orbits(p),audit=True)
            assert result["winning_sister_orbits"]==[1]
            assert result["fits"][0]["orbit_probabilities"]==p
            assert result["fits"][0]["correlations"]=={"sister":x,"cross":y}
            cases+=1
    for _ in range(200):
        c,d=rng.randint(1,8),rng.randint(1,8)
        b=max(c,d)+rng.randint(1,8)
        a=b+rng.randint(1,8)
        p=[F(v,a+b+c+d) for v in (a,b,c,d)]
        result=pool.clock_ml(table_from_orbits(p),audit=True)
        assert result["winning_sister_orbits"]==[1]
        assert result["fits"][0]["orbit_probabilities"]==[p[0],p[1],(p[2]+p[3])/2,(p[2]+p[3])/2]
        cases+=1
    all_constant=pool.clock_ml(table_from_orbits([F(1),F(0),F(0),F(0)]))
    assert all_constant["winning_sister_orbits"]==[1,2,3]
    cases+=1
    return cases


if __name__=="__main__":
    report={"literal_pruning_cases":pruning_checks(),"global_profile_ML":global_fit_checks(),
            "population_and_positive_neighborhood_recovery":recovery_checks(),
            "status":"all checks exact rational; zero-count boundary fits included; no Lean execution"}
    print(json.dumps(report,indent=2))
