#!/usr/bin/env python3
"""Exact checks of actual arbitrary-ultrametric orbits and exchangeable mixtures.

This finite experiment complements the universal source proofs. It neither
invokes Lean nor tests an assumed orbit-average/coercivity identity.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path
import json
import random

from verify import edge, distance, osc

ROOT = Path(__file__).resolve().parents[1]
RNG = random.Random(20261130)


def is_ultrametric(n, u):
    for a, b, c in combinations(range(n), 3):
        vals = sorted((u[edge(a,b)], u[edge(a,c)], u[edge(b,c)]))
        if vals[1] != vals[2]:
            return False
    return True


def relabel(n, u, sigma):
    result = {}
    for (a,b), value in u.items():
        result[edge(sigma[a],sigma[b])] = value
    assert len(result) == n*(n-1)//2
    return result


def random_ultrametric(n, tied=False):
    clusters = [{i} for i in range(n)]
    height = Q(RNG.randint(-3,2), 3)
    u = {}
    while len(clusters) > 1:
        i, j = sorted(RNG.sample(range(len(clusters)), 2), reverse=True)
        left, right = clusters.pop(i), clusters.pop(j)
        height += Q(RNG.randint(0 if tied else 1, 6), RNG.randint(1,5))
        for a in left:
            for b in right:
                u[edge(a,b)] = height
        clusters.append(left | right)
    assert is_ultrametric(n, u)
    return u


def local(v, t):
    r,a,b = t
    return v[edge(a,b)] - min(v[edge(r,a)],v[edge(r,b)])


def check_orbit(n, u, v, report):
    assert is_ultrametric(n, u)
    triples = list(permutations(range(n),3))
    perms = list(permutations(range(n)))
    T = len(triples)
    R, D = osc(u), osc(v)
    S = sum((max(v[edge(r,a)],v[edge(r,b)],v[edge(a,b)]) -
             min(v[edge(r,a)],v[edge(r,b)],v[edge(a,b)])
             for r,a,b in triples), Q())
    assert 3*sum((local(v,t) for t in triples),Q()) == S
    assert D <= 2*S
    if R:
        lo, hi = min(u.values()), max(u.values())
        witnesses = [t for t in triples if u[edge(t[1],t[2])]==lo
                     and u[edge(t[0],t[1])]==hi and u[edge(t[0],t[2])]==hi]
        assert witnesses
        t = witnesses[0]
        images = [tuple(sigma[i] for i in t) for sigma in perms]
        counts = {s:images.count(s) for s in triples}
        assert set(counts.values()) == {len(perms)//T}
        assert Q(sum((local(v,s) for s in images),Q()),len(perms)) == S/(3*T)
        for sigma, image in zip(perms,images):
            d = distance(v,relabel(n,u,sigma))
            assert d >= R+local(v,image)
            assert d*d >= R*R+2*R*local(v,image)
            report['individual_square_inequalities'] += 1
    loss = Q(sum((distance(v,relabel(n,u,sigma))**2 for sigma in perms),Q()),len(perms))
    assert loss >= R*R + R*D/(3*T)
    if R and D:
        assert loss > R*R
        assert D <= (loss-R*R)/(R/(3*T))
    if not R:
        assert loss == D*D
    report['orbit_objectives'] += 1
    report['relabeled_distances'] += len(perms)
    return loss


def main():
    report = {'status':'passed','arithmetic':'exact rational','lean_compiled':False,
              'ultrametrics':0,'without_complete_root_outgroup':0,
              'orbit_objectives':0,'relabeled_distances':0,
              'individual_square_inequalities':0,'mixture_objectives':0,
              'all_star_objectives':0,'negative_controls':[]}
    per_n = []
    for n in range(3,7):
        edges = list(combinations(range(n),2))
        if n <= 4:
            inputs = [dict(zip(edges,vals)) for vals in product((Q(-1),Q(0),Q(2)),repeat=len(edges))]
            inputs = [u for u in inputs if is_ultrametric(n,u)]
        else:
            inputs = [random_ultrametric(n,tied=bool(i%2)) for i in range(10 if n==5 else 6)]
            inputs.append({e:Q(7,3) for e in edges})
        candidates = [{e:Q(x) for e,x in zip(edges,vals)}
                      for vals in product((-1,0,1),repeat=len(edges))] if n==3 else [
            {e:Q(RNG.randint(-7,7),RNG.randint(1,5)) for e in edges}
            for _ in range(10 if n<6 else 5)]
        candidates.append({e:Q(9,7) for e in edges})
        report['ultrametrics'] += len(inputs)
        for u in inputs:
            if not any(all(u[edge(r,x)]==max(u.values()) for x in range(n) if x!=r)
                       for r in range(n)):
                report['without_complete_root_outgroup'] += 1
        per_n.append({'taxa':n,'input_ultrametrics':len(inputs),'candidates':len(candidates)})
        for v in candidates:
            losses = [check_orbit(n,u,v,report) for u in inputs]
            weights = [Q(RNG.randint(1,9)) for _ in inputs]
            total = sum(weights,Q())
            weights = [w/total for w in weights]
            F = sum((w*loss for w,loss in zip(weights,losses)),Q())
            F0 = sum((w*osc(u)**2 for w,u in zip(weights,inputs)),Q())
            meanR = sum((w*osc(u) for w,u in zip(weights,inputs)),Q())
            assert F >= F0+meanR*osc(v)/(3*n*(n-1)*(n-2))
            assert (meanR > 0) == any(w>0 and osc(u)>0 for w,u in zip(weights,inputs))
            report['mixture_objectives'] += 1
            star_values = (Q(-17,3),Q(0),Q(5,2))
            star_loss = sum((distance(v,{e:c for e in edges})**2 for c in star_values),Q())/3
            assert star_loss == osc(v)**2
            report['all_star_objectives'] += 1
    # Exchangeability is a substantive hypothesis: a point mass at a nonstar
    # tree is minimized at that tree, not at the star.
    u = {edge(0,1):Q(1),edge(0,2):Q(2),edge(1,2):Q(2)}
    zero = {e:Q() for e in u}
    assert distance(u,u)**2 < distance(zero,u)**2
    report['negative_controls'].append('A nonexchangeable nonstar point mass has a nonstar mean.')
    # Ultrametric support is needed for the positive linear margin. At a
    # strict ordering of all pair coordinates, small perturbations have
    # quadratic orbit loss and violate the asserted ultrametric margin.
    n=4
    u = {e:Q(i) for i,e in enumerate(combinations(range(n),2))}
    assert not is_ultrametric(n,u)
    v = {e:Q(1,1000) if e==(0,1) else Q() for e in u}
    perms = list(permutations(range(n)))
    F = sum((distance(v,relabel(n,u,sigma))**2 for sigma in perms),Q())/len(perms)
    F0 = osc(u)**2
    margin = osc(u)*osc(v)/(3*n*(n-1)*(n-2))
    assert F-F0 < margin
    report['negative_controls'].append({
        'nonultrametric_exchangeable_orbit':'The ultrametric linear margin fails.',
        'actual_gap':str(F-F0),'claimed_ultrametric_gap':str(margin)})
    report['cases'] = per_n
    report['scope'] = 'Finite exact tests of the universal orbit and probability proofs; not a proof of priority or a Lean kernel check.'
    (ROOT/'checks/exchangeable-results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__=='__main__':
    main()
