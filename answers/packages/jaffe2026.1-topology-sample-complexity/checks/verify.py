"""Independent synthetic normal-projection and product-minimax checks."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, isclose, sqrt, log
from random import Random
from pathlib import Path
import json
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"code"))
from topology_folds import (TripodTopology, compatible, directional_cover_log_size,
                             normal_factors, product_family_risk, tripod_anytime_bound)


@lru_cache(maxsize=None)
def binaries(taxa):
    if len(taxa)==1:
        return (frozenset(),)
    first, *rest = sorted(taxa)
    trees = []
    for k in range(len(rest)):
        for subset in combinations(rest,k):
            left = frozenset((first,*subset))
            right = taxa-left
            branches = frozenset(s for s in (left,right) if len(s)>1)
            for x in binaries(left):
                for y in binaries(right):
                    trees.append(x | y | branches)
    return tuple(trees)


def check_normal_factors(stats):
    for n in range(3,6):
        taxa = frozenset(range(n))
        trees = binaries(taxa)
        faces = {frozenset(s) for t in trees for k in range(len(t)+1) for s in combinations(t,k)}
        for sigma in sorted(faces, key=str):
            vertices = normal_factors(taxa,sigma)
            assert sum(len(v.children)-2 for v in vertices)==n-2-len(sigma)
            for tree in trees:
                observation = {a:len(a) for a in tree}
                projected = [v.embed(c) for v in vertices for c in v.project(observation)]
                expected = {clade for clade in tree-sigma
                            if all(compatible(clade,old) for old in sigma)}
                assert len(projected)==len(expected)
                assert set(projected)==expected
                stats["outside_chart_projection_checks"] += 1
            for v in vertices:
                for k in range(2,len(v.children)):
                    for c in combinations(range(len(v.children)),k):
                        edge = v.embed(c)
                        assert list(v.project({edge:3}).values())==[3]
                        stats["normal_clade_round_trips"] += 1


def check_mixed_direction(stats):
    a,b,c = (frozenset(pair) for pair in ((1,3),(1,2),(3,4)))
    leaves = (1,2,3,4)
    profile = {a:F(2,5),b:F(3,10),c:F(3,10)}
    rays = [frozenset(s) for k in (2,3) for s in combinations(leaves,k)]
    for ray in rays:
        expectation = sum(score if clade==ray else 0 if compatible(clade,ray) else -score
                          for clade,score in profile.items())
        assert expectation < 0
        stats["strict_axis_scores"] += 1
    assert not compatible(a,b) and not compatible(a,c) and compatible(b,c)
    assert F(3,5)/sqrt(2)-F(2,5)>0
    assert F(3,5)**2>2*F(2,5)**2
    stats["positive_mixed_directions"] += 1


def product_loss(point, sample):
    def component(a,b):
        page, r = a
        other, s = b
        return (r-s)**2 if page==other else (r+s)**2
    return sum(component(a,b) for row in sample for a,b in zip(point,row))


def check_tripod_topology(stats):
    rng = Random(260924816)
    leaves = frozenset(range(9))
    blocks = tuple(frozenset(range(v,v+3)) for v in (0,3,6))
    coarse = frozenset((*blocks,blocks[0]|blocks[1]))
    for _ in range(45):
        estimator = TripodTopology(leaves,coarse)
        data = []
        n = rng.randint(2,15)
        for i in range(n):
            row = tuple((rng.randrange(3),rng.randint(0,5)) for _ in range(3))
            data.append(row)
            observation = dict.fromkeys(coarse,1)
            for (page,radius), resolutions in zip(row, estimator.resolutions):
                observation[resolutions[page]] = radius
            estimator.add(observation)
        fold_scores = tuple(estimator.fold_sums())
        point = []
        expected = set(coarse)
        for v, resolutions in enumerate(estimator.resolutions):
            sums = [0, 0, 0]
            for row in data:
                page, radius = row[v]
                sums[page] += radius
            scores = tuple(2*s-sum(sums) for s in sums)
            assert scores == fold_scores[v]
            page = max(range(3),key=scores.__getitem__)
            point.append((page,F(max(0,scores[page]),n)))
            if scores[page] > 0:
                expected.add(resolutions[page])
        assert estimator.topology()==expected
        loss = product_loss(point,data)
        for _ in range(25):
            random_point = [(rng.randrange(3),F(rng.randint(0,30),5)) for _ in range(3)]
            assert product_loss(random_point,data)>=loss
            stats["independent_product_objective_checks"] += 1
    assert tripod_anytime_bound(100,[1,1],[.3,.3],[True,False])<1
    assert isclose(directional_cover_log_size(4,2.,.1),log(15)+2*log(161))


def binom_probability(n,k,p):
    return comb(n,k)*p**k*(1-p)**(n-k)


def check_product_decision(stats):
    for gap in (F(1,8),F(1,4),F(1,3)):
        p = (1+gap)/2
        for n in range(1,7):
            for m in range(1,4):
                exact_error, total_risk = product_family_risk(n,m,gap)
                success = F()
                for counts in product(range(n+1),repeat=m):
                    likelihoods = []
                    for truth in product((p, 1-p), repeat=m):
                        weight = F(1,2**m)
                        for k,q in zip(counts,truth):
                            weight *= binom_probability(n,k,q)
                        likelihoods.append(weight)
                    success += max(likelihoods)
                    stats["exact_joint_posterior_terms"] += len(likelihoods)
                assert total_risk==1-success
                stats["exact_minimax_instances"] += 1

            # Follow the nonabsorbed walk explicitly for additional steps, and
            # then add its exact gambler's-ruin probability of hitting zero.
            alive = {2*k-n:binom_probability(n,k,p) for k in range(n+1) if 2*k>n}
            crossed = 1-sum(alive.values())
            for _ in range(10):
                following = defaultdict(F)
                for position, weight in alive.items():
                    following[position+1] += weight*p
                    if position==1:
                        crossed += weight*(1-p)
                    else:
                        following[position-1] += weight*(1-p)
                alive = following
            crossed += sum(weight*((1-p)/p)**position for position,weight in alive.items())
            assert crossed==2*exact_error
            stats["exact_last_passage_identities"] += 1
            assert exact_error >= (1-gap**2)**n/4


if __name__=="__main__":
    first = frozenset((0, 1))
    second = frozenset((0, 2))
    large = TripodTopology(range(3), ())
    for clade in (first, first, second):
        large.add({clade: 1e308})
    assert large.topology() == {first}

    counts=Counter()
    check_normal_factors(counts)
    check_mixed_direction(counts)
    check_tripod_topology(counts)
    check_product_decision(counts)
    print(json.dumps(dict(counts),indent=2,sort_keys=True))
