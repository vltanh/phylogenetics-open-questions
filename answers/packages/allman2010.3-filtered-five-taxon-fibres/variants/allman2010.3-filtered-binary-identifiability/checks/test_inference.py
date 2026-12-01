#!/usr/bin/env python3
"""Check the inverse against independent exact hidden-state probabilities."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from infer_parameters import infer, PAIRS, _chart, _domain

def observations(edges):
    a,b,c,d,e,u,v = edges
    def transition(z,i,j):
        return (1+(z if i == j else -z))/2
    masses = []
    for pair in combinations(range(5),2):
        bits = [int(i in pair) for i in range(5)]
        mass = Q(0)
        for h,g,f in product(range(2),repeat=3):
            mass += Q(1,2)*transition(c,h,bits[2])*transition(u,h,g)*transition(a,g,bits[0])*transition(b,g,bits[1])*transition(v,h,f)*transition(d,f,bits[3])*transition(e,f,bits[4])
        masses.append(mass)
    total = sum(masses)
    return dict(zip(PAIRS,(str(x/total) for x in masses)))

def assert_recovers(edges):
    result = infer(observations(edges))
    assert result["kind"] == "unique",result
    assert {k:Q(v) for k,v in result["fidelity_squares"].items()} == dict(zip("abcdeuv",(x*x for x in edges)))

def assert_interval(result,z0):
    """Compare affine bounds with the original nonlinear domain at boundaries."""
    interval = result["parameter_interval"]
    lo = Q(interval["lower"])
    hi = None if interval["upper"] is None else Q(interval["upper"])
    assert lo < z0 and (hi is None or z0 < hi)
    assert not interval["lower_included"] and not interval["upper_included"]
    witness = Q(interval["witness"])
    assert lo < witness and (hi is None or witness < hi)
    r = {k:Q(v) for k,v in result["invariants"].items()}
    points = [Q(i,7) for i in range(1,80)]+[lo,lo-Q(1,10000),lo+Q(1,10000),witness]
    if hi is not None:
        points += [hi,hi-Q(1,10000),hi+Q(1,10000)]
    for z in points:
        try:
            w,q = _chart(r,z)
            admissible = z > 1 and w > 1 and _domain(q)
        except ValueError:
            admissible = False
        assert admissible == (lo < z and (hi is None or z < hi)),(z,interval)

def main():
    recovered = 0
    for a,c,d,e,u,v in product([Q(1,3),Q(1,2),Q(2,3)],[Q(1,4),Q(2,5)],
                               [Q(1,3),Q(2,5)],[Q(1,2),Q(3,4)],
                               [Q(1,4),Q(2,3)],[Q(1,3),Q(3,5)]):
        if a*u*(1+c*c) == c*(1+a*a):
            continue
        edges = (a,a,c,d,e,u,v)
        assert_recovers(edges)
        assert_recovers((d,e,c,a,a,v,u))
        recovered += 2
    fibers = 0
    for a,c in product([Q(1,2),Q(2,3)],[Q(1,4),Q(2,5)]):
        assert c < a
        u = c*(1+a*a)/(a*(1+c*c))
        edges = (a,a,c,Q(1,3),Q(1,2),u,Q(1,2))
        z0 = (1+a*a)/(1-a*a)
        for current in [edges,(edges[3],edges[4],c,a,a,edges[6],u)]:
            result = infer(observations(current),z0+Q(1,10000))
            assert result["kind"] == "one_parameter_fiber"
            assert result["determinant_factor"] == "0"
            assert result["evaluated_point"]["fidelity_squares"] != dict(zip("abcdeuv",(str(x*x) for x in current)))
            assert_interval(result,z0)
            fibers += 1
    double = (Q(1,2),Q(1,2),Q(1,3),Q(2,5),Q(2,5),Q(4,7),Q(2,3))
    result = infer(observations(double),Q(5,3)+Q(1,10000))
    assert result["cherry_case"] == "both_equal"
    assert result["kind"] == "one_parameter_fiber"
    assert_interval(result,Q(5,3))
    assert infer({pair:1 for pair in PAIRS})["kind"] == "empty_fiber"
    assert infer(observations((Q(1,2),Q(1,3),Q(2,5),Q(1,4),Q(3,5),Q(1,2),Q(2,3))))["kind"] == "outside_supported_strata"
    invalid = observations(double)
    invalid["13"] = str(Q(invalid["13"])+Q(1,1000))
    assert infer(invalid)["kind"] == "empty_fiber"
    try:
        infer(observations(double),0)
        raise AssertionError("an infeasible parameter was accepted")
    except ValueError:
        pass
    print(f"Recovered {recovered} positive models in both orientations; checked {fibers} single-equal singular fibers, exact open interval boundaries, the double-equal fiber, and rejection cases.")

if __name__ == "__main__":
    main()
