"""Independent link-cone distances for rooted BHV on four leaves."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
import json
from math import atan2, cos, exp, hypot, log, pi, sqrt
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from bhv_last_passage import counterexample_w1_bounds, folded_scores, folded_walk, localization_bound, resolving_clades

taxa = (1,2,3,4)
clades = [frozenset(s) for k in (2,3) for s in combinations(taxa,k)]


def compatible(a,b):
    return not (a & b) or a <= b or b <= a


links = {a: [b for b in clades if a != b and compatible(a,b)] for a in clades}
orthants = [(a,b) for a,b in combinations(clades,2) if compatible(a,b)]
shortest = {}
for root in clades:
    shortest[root] = {root:0}
    queue = [root]
    for a in queue:
        for b in links[a]:
            if b not in shortest[root]:
                shortest[root][b] = shortest[root][a]+1
                queue.append(b)


def length_and_direction(tree):
    active = [(a,tree[a]) for a in clades if tree.get(a,0)>0]
    if not active:
        return 0,{},None
    if len(active)==1:
        a,x = active[0]
        return x,{a:0},None
    (a,x),(b,y) = active
    angle = atan2(y,x)
    return hypot(x,y), {a:angle,b:pi/2-angle},(a,b)


def squared_distance(a,b):
    x, offsets_a, edge_a = length_and_direction(a)
    y, offsets_b, edge_b = length_and_direction(b)
    if not x or not y:
        return x*x+y*y
    angle = min(offsets_a[u]+shortest[u][v]*pi/2+offsets_b[v]
                for u in offsets_a for v in offsets_b)
    if edge_a is not None and edge_a == edge_b:
        u,_ = edge_a
        angle = min(angle, abs(offsets_a[u]-offsets_b[u]))
    return (x-y)**2+2*x*y*(1-cos(min(pi,angle)))


def check_derivatives(stats):
    rng = random.Random(260924816)
    step = 1e-6
    for spine in clades:
        if len(spine)==2:
            outside = tuple(x for x in taxa if x not in spine)
            children = (spine,(outside[0],),(outside[1],))
        else:
            children = tuple((x,) for x in sorted(spine))
        resolutions = resolving_clades(children)
        assert set(resolutions) == set(links[spine])
        for orthant in orthants:
            for _ in range(6):
                tree = dict(zip(orthant,(rng.uniform(0.1,4),rng.uniform(0.1,4))))
                scores = folded_scores(tree,resolutions)
                for length in (0.35,1.7,6.2):
                    z = {spine:length}
                    for j,B in enumerate(resolutions):
                        difference = (squared_distance({spine:length,B:step},tree) -
                                      squared_distance(z,tree))/step
                        assert abs(difference + 2*scores[j]) < 4e-5
                        stats["normal_derivatives"] += 1
                if not set(tree) & set(resolutions):
                    stats["foreign_endpoints"] += 1


def check_counterexample(stats):
    spine = frozenset((1,2))
    response = resolving_clades((spine,(3,),(4,)))
    good = [{spine:10,b:1} for b in response]
    foreign = {frozenset((1,3)):1,frozenset((1,3,4)):1}
    assert all(squared_distance(foreign,g)<144 for g in good)
    assert folded_scores(foreign,response) == (0,0,0)
    sequence = [foreign]*200 + good*3
    scores = list(folded_walk(sequence,response))
    result = counterexample_w1_bounds()
    assert result["population_distance_upper"]<10
    assert result["sample_distance_upper"]<1
    assert result["future_upcrossing_upper"]<1
    assert result["prefix_size"] == len(sequence)
    assert result["folded_last_crossing"] == max(i for i,v in enumerate(scores,start=1) if max(v)>0)
    assert scores[-1] == (-3,-3,-3)
    stats["nonlocal_counterexamples"] += 1


def check_distinct_rates(stats):
    spine = frozenset((1, 2))
    foreign_clades = (frozenset((1, 3)), frozenset((1, 3, 4)))
    radius = 100_000
    probability = F(1, radius)
    fraction = 20 * probability
    assert all(shortest[spine][clade] >= 2 for clade in foreign_clades)
    assert probability * (sqrt(104) + sqrt(2) * radius) < 2
    assert 20 - 10 / sqrt(2) > 2
    assert 1 - F(1, 20) + F(2, 100) * exp(1 / 5) < F(975, 1000)
    assert probability + (1 - probability) * F(975, 1000) < F(9875, 10000)
    assert 2 * fraction * log(40) < F(2, 1000) < F(125, 10000)
    assert F(1, 10) * (1 - probability) / 2 > F(25, 1000)
    stats["exponential_rate_counterexamples"] += 1


def check_product_means(stats):
    rng = random.Random(125223)
    spine = frozenset((1,2))
    resolutions = resolving_clades((spine,(3,),(4,)))
    for _ in range(35):
        data = [{spine:rng.randint(1,5),rng.choice(resolutions):rng.randint(1,7)}
                for _ in range(rng.randint(2,12))]
        n = len(data)
        mean_spine = sum(t[spine] for t in data)/n
        sums = list(folded_walk(data,resolutions))[-1]
        j = max(range(3),key=sums.__getitem__)
        mean = {spine:mean_spine,resolutions[j]:max(sums[j]/n,0)}
        best = sum(squared_distance(mean,t) for t in data)
        for _ in range(25):
            test = {spine:rng.uniform(0,7),rng.choice(resolutions):rng.uniform(0,10)}
            assert best <= sum(squared_distance(test,t) for t in data)+1e-9
            stats["book_objective_comparisons"]+=1
    past = 1
    for n in (1,10,100,1000,5000):
        bound = localization_bound(n,20,10)
        assert 0<=bound<=past
        past=bound
        stats["finite_tail_bound_checks"]+=1


def check_reference_inputs():
    resolutions = resolving_clades(((1, 2), (3,), (4,)))
    data = [{resolutions[0]: 1}, {resolutions[1]: 1}]
    assert list(folded_walk(data, iter(resolutions))) == [(1, -1, -1), (0, 0, -2)]
    assert localization_bound(1000, 2e200, 1e200) == localization_bound(1000, 20, 10)
    assert localization_bound(1000, 1e200, 1e-200) == 1.0


if __name__ == "__main__":
    stats=Counter()
    check_derivatives(stats)
    check_counterexample(stats)
    check_distinct_rates(stats)
    check_product_means(stats)
    check_reference_inputs()
    print(json.dumps(dict(stats),indent=2,sort_keys=True))
