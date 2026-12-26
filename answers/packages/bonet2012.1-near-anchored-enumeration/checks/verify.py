#!/usr/bin/env python3
"""Independent graph/four-point oracle versus near-anchor solver.

No theorem is inferred from finite testing. Seeds are fixed and all arithmetic
is exact. The truth oracle does not call the rooted triple predicate or BUILD.
"""
from __future__ import annotations
from itertools import combinations
from pathlib import Path
import json
import random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from near_anchor import Solver, build, displays, insertions, leaves, restrict, triples


def trees(n):
    if n < 3:
        raise ValueError()
    current = [frozenset({(0, -1), (1, -1), (2, -1)})]
    for x in range(3, n):
        nxt = []
        v = -(x-1)
        for edges in current:
            for edge in sorted(edges):
                a, b = edge
                nxt.append((edges - {edge}) | {(a, v), (b, v), (x, v)})
        current = nxt
    return current


def distances(edges):
    adj = {}
    for a, b in edges:
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    result = {}
    for x in adj:
        if x < 0:
            continue
        stack = [(x, None, 0)]
        while stack:
            v, p, d = stack.pop()
            result[x, v] = d
            stack.extend((w, v, d+1) for w in adj[v] if w != p)
    return result


def qset(edges, n):
    d = distances(edges)
    out = set()
    for a, b, c, e in combinations(range(n), 4):
        options = [(d[a,b]+d[c,e], (a,b,c,e)),
                   (d[a,c]+d[b,e], (a,c,b,e)),
                   (d[a,e]+d[b,c], (a,e,b,c))]
        out.add(min(options)[1])
    return frozenset(out)


def to_graph(t, anchor):
    out = set()
    next_v = -1
    def walk(s):
        nonlocal next_v
        if isinstance(s, int):
            return s
        v = next_v
        next_v -= 1
        for child in s:
            out.add((v, walk(child)))
        return v
    v = walk(t)
    out.add((anchor,v))
    return frozenset(out)


def run():
    rng = random.Random(20121202)
    count = {'graph_trees': 0, 'quartet_profiles': 0, 'all_solution_comparisons': 0,
             'triple_sets': 0, 'insertion_restrictions': 0, 'quartet_disjunctions': 0,
             'unique_classifications': 0}
    # Exhaustive rooted-triplet compatibility truth on four leaves, via an
    # extra anchor and independently generated unrooted graph trees.
    all5 = [(e, qset(e,5)) for e in trees(5)]
    rt = [(a,b,c) for a,b in combinations(range(1,5),2) for c in range(1,5) if c not in (a,b)]
    # Normalize the unrooted quartet associated with each rooted triple.
    def anchored_q(r):
        a,b,c = r
        return (0,c,a,b)
    for mask in range(1 << len(rt)):
        req = frozenset(rt[j] for j in range(len(rt)) if mask >> j & 1)
        expected = any(all(anchored_q(r) in qs for r in req) for _,qs in all5)
        found = build(frozenset(range(1,5)), req)
        assert (found is not None) == expected
        if found is not None:
            qs = qset(to_graph(found,0),5)
            assert all(anchored_q(r) in qs for r in req)
        count['triple_sets'] += 1
    for n in range(4,8):
        graph = [(e,qset(e,n)) for e in trees(n)]
        count['graph_trees'] += len(graph)
        # Build a unique rooted representative of every graph through solver
        # on the complete compatible quartet set; full quartets define a tree.
        for e, qs in graph if n <= 6 else []:
            root = Solver(n,qs,anchor=0).feasible()
            assert root is not None and qset(to_graph(root,0),n)==qs
            for a,b,c,d in combinations(range(1,n),4):
                disj = ((displays(root,(a,b,c)) and displays(root,(a,b,d))) or
                        (displays(root,(c,d,a)) and displays(root,(c,d,b))))
                assert disj == ((a,b,c,d) in qs)
                count['quartet_disjunctions'] += 1
            prefix = restrict(root, frozenset(range(1,n-1)))
            candidates = list(insertions(prefix,n-1))
            assert len(candidates)==2*(n-2)-1
            assert len(set(candidates))==len(candidates)
            assert root in candidates
            assert all(restrict(t, frozenset(range(1,n-1)))==prefix for t in candidates)
            count['insertion_restrictions'] += len(candidates)
        candidates = [(a,b,c,d) for a,b,c,d in combinations(range(n),4)]
        candidates = [r for a,b,c,d in candidates for r in [(a,b,c,d),(a,c,b,d),(a,d,b,c)]]
        profiles = [frozenset(), graph[0][1], frozenset(candidates)] if n <= 6 else [frozenset()]
        if n == 4:
            profiles += [frozenset(candidates[j] for j in range(3) if mask >> j & 1) for mask in range(8)]
        for _ in range(90 if n <= 6 else 15):
            source = rng.choice(graph)[1]
            if rng.randrange(2):
                req = set(rng.sample(sorted(source),min(len(source),rng.randrange(7))))
            else:
                req = set(rng.sample(candidates,min(len(candidates),rng.randrange(7))))
            profiles.append(frozenset(req))
        for req in profiles:
            expected = {qs for _,qs in graph if req <= qs}
            # Avoid exponential incompatible full table case for large n;
            # contradictory support is still correctly handled by small tests.
            if len(req)>20 and len(req)!=len(graph[0][1]):
                continue
            for anchor in range(n) if n <= 5 else [0, n-1]:
                solver=Solver(n,req,anchor)
                got=list(solver.enumerate())
                observed=[qset(to_graph(t,anchor),n) for t in got]
                assert len(set(observed))==len(observed)
                assert set(observed)==expected, (n,req,anchor,len(observed),len(expected))
                status,witnesses=Solver(n,req,anchor).uniqueness()
                assert status==('incompatible' if not expected else 'unique' if len(expected)==1 else 'multiple')
                count['unique_classifications'] += 1
                count['all_solution_comparisons'] += 1
            count['quartet_profiles'] += 1
    # A moderately larger near-anchor instance: all rooted-at-zero triples
    # from a chosen tree plus one exception. Stop after two outputs.
    n=18
    t=1
    for x in range(2,n):
        t=(t,x)
    req={(0,c,a,b) for a,b,c in triples(t)}
    req.add((1,2,3,4))
    s=Solver(n,req,0)
    status,wit=s.uniqueness()
    assert s.k==1 and status=='unique' and len(wit)==1
    count['large_instance_taxa']=n
    count['large_instance_oracle_calls']=s.counters.oracle_calls
    count['large_instance_build_calls']=s.counters.build_calls
    return count

if __name__=='__main__':
    result=run()
    print(json.dumps(result,indent=2,sort_keys=True))
