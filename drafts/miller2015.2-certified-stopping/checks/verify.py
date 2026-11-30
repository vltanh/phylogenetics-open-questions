#!/usr/bin/env python3
"""Exact independent finite-star checks; no numerical optimizer or floating arithmetic."""
from __future__ import annotations
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from certificates import (SturmAccumulator, accepts_tolerance, check_law, check_transport,
    radius_enclosure, sparse_transport, star_distance, star_interpolate, star_point)


def independent_risk(points, weights, x):
    """Standalone distance expression instead of the implementation's distance function."""
    return sum((w * ((x[1]-p[1])**2 if x[0] == p[0] else (x[1]+p[1])**2)
                for p, w in zip(points, weights)), F(0))


def independent_mean(points, weights):
    moments = defaultdict(F)
    total = F(0)
    for (page, r), w in zip(points, weights):
        moments[page] += r*w
        total += r*w
    choices = [(F(0), (0,F(0)))]
    for page, moment in moments.items():
        radius = max(F(0), 2*moment-total)
        point = (page,radius) if radius else (0,F(0))
        choices.append((radius,point))
    return min((x for _, x in choices), key=lambda x: independent_risk(points,weights,x))


def check_case(points, weights, path):
    calls = [0]
    def distance(x,y):
        calls[0] += 1
        return star_distance(x,y)
    acc = SturmAccumulator(points,weights,path[0],distance,star_interpolate)
    for i in path[1:]:
        acc.update(i)
    before = calls[0]
    c = acc.certify()
    m = len(points)
    assert calls[0]-before <= 2*m-1
    assert len(c.coupling) <= 2*m-1
    assert c.empirical_risk == independent_risk(points,c.frequencies,c.center)
    assert c.gap >= 0
    check_transport(weights,c.frequencies,c.coupling)
    b = independent_mean(points,weights)
    err = star_distance(c.center,b)
    assert 2*err*err <= c.gap+2*err*c.transport
    lo,hi = c.radius(12)
    assert err <= hi
    assert accepts_tolerance(c.gap,c.transport,hi)
    if lo < hi:
        assert not accepts_tolerance(c.gap,c.transport,lo)
    # Check the entire lower quadratic model on multiple unrelated query points.
    for page in range(max(x[0] for x in points)+2):
        for r in (F(0),F(1,3),F(2),F(9)):
            z=star_point(page,r)
            assert star_distance(c.center,z)**2+c.normalized_credit <= independent_risk(points,c.frequencies,z)
    return c,err


def rejected(fn):
    try:
        fn()
    except (ValueError,TypeError):
        return 1
    raise AssertionError('Invalid input was accepted')


def main():
    rng=random.Random(20261129)
    counts={}
    points=[star_point(0,F(1)),star_point(1,F(1)),star_point(2,F(4)),star_point(0,F(0))]
    weights=[F(1,3),F(1,3),F(1,6),F(1,6)]
    exhaustive=0
    for length in range(1,5):
        for path in product(range(4),repeat=length):
            check_case(points,weights,path)
            exhaustive+=1
    counts['exhaustive_paths']=exhaustive
    for _ in range(600):
        pages=rng.randrange(2,10)
        m=rng.randrange(1,13)
        pts=[star_point(rng.randrange(pages),F(rng.randrange(0,30),rng.randrange(1,8))) for _ in range(m)]
        ws=[rng.randrange(1,16) for _ in range(m)]
        ws=[F(w,sum(ws)) for w in ws]
        path=[rng.randrange(m) for _ in range(rng.randrange(1,45))]
        check_case(pts,ws,path)
    counts['random_weighted_paths']=600
    sharp=0
    for ai in range(1,8):
        a=F(ai,3)
        for delta in range(0,11):
            c=2*a+F(delta,4)
            pts=[star_point(0,a),star_point(1,a),star_point(2,c),star_point(0,0)]
            ws=[F(1,3),F(1,3),2*a/(3*c),(c-2*a)/(3*c)]
            cert,err=check_case(pts,ws,[0,1,2])
            assert cert.center == star_point(2,c/3)
            assert cert.normalized_credit == 2*a*a/3+2*c*c/9
            assert cert.gap == 4*a*c/9
            assert cert.transport == (c-2*a)/3
            assert err == c/3
            assert 2*err*err == cert.gap+2*err*cert.transport
            assert cert.accepts(err)
            assert not cert.accepts(err-F(1,10000))
            # All feasible plans have cost at least the difference of radial expectations.
            radial_diff=sum(q*x[1] for q,x in zip(cert.frequencies,pts))-sum(p*x[1] for p,x in zip(ws,pts))
            assert radial_diff == cert.transport
            sharp+=1
    counts['sharp_positive_gap_families']=sharp
    for w in (F(0),F(1,7),F(1),F(100)):
        pts=[star_point(0,w),star_point(1,w)]
        cert,err=check_case(pts,[F(1,2),F(1,2)],[0])
        assert cert.gap == 0 and cert.transport == w and err == w
        assert radius_enclosure(F(0),w)==(w,w)
    counts['sharp_zero_gap_families']=4
    invalid=0
    invalid+=rejected(lambda:check_law([F(1,2)]))
    invalid+=rejected(lambda:check_law([F(-1),F(2)]))
    invalid+=rejected(lambda:check_law([0.5,0.5]))
    invalid+=rejected(lambda:check_transport(weights,[F(1,3)]*3+[F(0)],[(0,0,F(1))]))
    invalid+=rejected(lambda:star_point(0,F(-1)))
    invalid+=rejected(lambda:radius_enclosure(F(-1),F(1)))
    invalid+=rejected(lambda:accepts_tolerance(F(0),F(0),F(-1)))
    invalid+=rejected(lambda:SturmAccumulator(points,weights,5,star_distance,star_interpolate))
    counts['invalid_inputs_rejected']=invalid
    # Formula test for arbitrary binary merge hierarchies, separately from the sequential code.
    for _ in range(160):
        m=rng.randrange(2,10)
        pts=[star_point(rng.randrange(5),F(rng.randrange(10))) for _ in range(m)]
        nodes=[(pts[i],F(0),[F(int(i==j)) for j in range(m)]) for i in range(m)]
        rng.shuffle(nodes)
        while len(nodes)>1:
            x,L,p=nodes.pop(); y,M,q=nodes.pop(); t=F(rng.randrange(0,11),10)
            z=star_interpolate(x,y,t)
            C=(1-t)*L+t*M+t*(1-t)*star_distance(x,y)**2
            ws=[(1-t)*a+t*b for a,b in zip(p,q)]
            nodes.insert(0,(z,C,ws))
        x,L,q=nodes[0]
        for page in range(6):
            z=star_point(page,F(rng.randrange(8)))
            assert star_distance(x,z)**2+L <= independent_risk(pts,q,z)
    counts['weighted_merge_hierarchies']=160
    out={'status':'passed','arithmetic':'fractions.Fraction throughout','counts':counts,
         'lean':'not compiled or elaborated','scope':'exact independent star/objective/coupling checks; not a proof of general CAT(0) geometry'}
    print(json.dumps(out,indent=2))
    (ROOT/'checks'/'verification-results.json').write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__': main()
