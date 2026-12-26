#!/usr/bin/env python3
"""Independent finite DCT graph checks and exact arithmetic stress cases."""
from collections import deque
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
from random import Random
import json
import time
from caterpillar_distance import (distance, make_tree, parse, attachments,
    ranked_reduction, fenwick_inversions, profile_formula, four_piece_profiles)
from reference_dct import distance as general_distance


def canonical_order(p):
    p = list(p)
    if p[0] > p[1]:
        p[0], p[1] = p[1], p[0]
    return tuple(p)


def graph(n, m):
    """Literal legal unit length and NNI moves, with no formula or FindPath."""
    orders = [p for p in permutations(range(n)) if p[0] < p[1]]
    clocks = list(combinations(range(1,m+1), n-1))
    states = [(p,q) for p in orders for q in clocks]
    ids = {state:i for i,state in enumerate(states)}
    adjacency = [[] for _ in states]
    for k, (p,q) in enumerate(states):
        neighbours = set()
        for i in range(n-1):
            for direction in (-1,1):
                r = list(q)
                r[i] += direction
                if (0 < r[i] <= m and (i == 0 or r[i-1] < r[i])
                        and (i == n-2 or r[i] < r[i+1])):
                    neighbours.add((p,tuple(r)))
        for i in range(n-2):
            if q[i+1] != q[i]+1:
                continue
            for low in ([0,1] if i == 0 else [i+1]):
                r = list(p)
                r[low],r[i+2] = r[i+2],r[low]
                neighbours.add((canonical_order(r),q))
        adjacency[k] = [ids[x] for x in neighbours]
    return states, adjacency


def check_all_pairs():
    output = []
    for n,m in [(2,6),(3,5),(4,5),(5,5)]:
        states, adjacency = graph(n,m)
        trees = [make_tree(p,q) for p,q in states]
        pairs = 0
        for i, t in enumerate(trees):
            ds = [-1]*len(states)
            ds[i] = 0
            queue = deque([i])
            while queue:
                x = queue.popleft()
                for y in adjacency[x]:
                    if ds[y] == -1:
                        ds[y] = ds[x]+1
                        queue.append(y)
            assert min(ds) >= 0
            for j in range(i,len(states)):
                got = distance(t, trees[j], maximum_time=m)
                assert got == ds[j], (n,m,states[i],states[j],got,ds[j])
                pairs += 1
        output.append({'taxa':n,'maximum_time':m,'vertices':len(states),
                       'undirected_edges':sum(map(len,adjacency))//2,'all_pairs':pairs})
    return output


def check_inversion_reduction():
    cases = 0
    for n in range(2,8):
        target = make_tree(tuple(range(n)), tuple(range(1,n)))
        for p in permutations(range(n)):
            if p[0] > p[1]:
                continue
            source = make_tree(p, tuple(range(1,n)))
            t,r = parse(source),parse(target)
            permutation,correction = ranked_reduction(t,r)
            assert sorted(permutation) == list(range(n))
            expected = sum(permutation[i] > permutation[j]
                           for i in range(n) for j in range(i+1,n))
            assert fenwick_inversions(permutation) == expected
            source_rank = {a:max(0,k-1) for k,a in enumerate(p)}
            target_rank = {a:max(0,a-1) for a in range(n)}
            published_pairs = sum(source_rank[a] < source_rank[b]
                                  and target_rank[a] > target_rank[b]
                                  for a in range(n) for b in range(n))
            published_records = sum(
                source_rank[a] < min(source_rank[0],source_rank[1])
                and all(target_rank[b] > target_rank[a]
                        for b in range(n) if b != a and source_rank[b] <= source_rank[a])
                for a in range(n))
            assert (expected,correction) == (published_pairs,published_records)
            assert expected-correction == general_distance(source,target)
            cases += 1
    return cases


def chart_cost(h,g):
    return sum(abs(a-b) for a,b in zip(h,g))-abs(min(h)-min(g))


def check_four_piece(h,g):
    route = four_piece_profiles(h,g)
    total = 0
    for u,v in zip(route,route[1:]):
        common = [i for i in range(len(h)) if u[i] == min(u) and v[i] == min(v)]
        assert len(common) >= 2, (h,g,route,common)
        total += chart_cost(u,v)
    assert total == profile_formula(h,g)


def check_random():
    rng = Random(20261130)
    cases = 0
    for n in range(2,25):
        for iteration in range(40):
            p,q = list(range(n)),list(range(n))
            rng.shuffle(p);rng.shuffle(q)
            a = sorted(rng.sample(range(1,8*n),n-1))
            b = sorted(rng.sample(range(1,8*n),n-1))
            if iteration == 0:
                a = [x*10**100 for x in a]
                b = [x*10**100+17 for x in b]
            t,r = make_tree(p,a),make_tree(q,b)
            got = distance(t,r,certificate=True)
            assert got.distance == general_distance(t,r)
            assert distance(r,t) == got.distance
            h,g = attachments(parse(t)),attachments(parse(r))
            assert got.height_distance == profile_formula(h,g)
            check_four_piece(h,g)
            # Tied weak profiles, including disjoint cherries, exact rationals.
            hf = [Fraction(x//4,7) for x in h]
            gf = [Fraction(x//3,11) for x in g]
            check_four_piece(hf,gf)
            cases += 1
    return cases


def check_iterative_parser():
    n = 20000
    t = make_tree(range(n),range(1,n))
    start = time.perf_counter()
    assert distance(t,t) == 0
    return {'taxa':n,'elapsed_seconds':round(time.perf_counter()-start,6)}


def check_invalid():
    bad = [0,(1,0,0),(0,0,1),(1,0,2),(2,(1,0,1),(1,2,3)),
           (1,(2,0,1),2),(3,(3,0,1),2),(True,0,1)]
    for tree in bad:
        try:
            parse(tree)
        except ValueError:
            pass
        else:
            raise AssertionError(('accepted invalid tree',tree))
    return len(bad)


if __name__ == '__main__':
    report = {'all_pair_graphs':check_all_pairs(),
              'ranked_permutation_checks':check_inversion_reduction(),
              'random_general_oracle_checks':check_random(),
              'iterative_input_check':check_iterative_parser(),
              'rejected_invalid_inputs':check_invalid(),
              'lean_compilation':'not run by this Python checker'}
    destination = Path(__file__).with_name('verification.json')
    destination.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
