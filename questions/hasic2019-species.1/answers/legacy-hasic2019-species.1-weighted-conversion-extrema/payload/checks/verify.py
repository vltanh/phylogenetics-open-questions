#!/usr/bin/env python3
"""Independent finite audit of raw extended histories and exact rational costs.

Enumerates ALL event-count signatures of histories with at most B duplication
nodes.  No LCA normalization, optimal-cost formula, or candidate solver is used
in the enumeration.  Extinct subtrees and hidden duplications are allowed.
Different histories with identical projection and per-species event counts are
merged because their optimized matching cost is identical.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
from solver import solve, taxa, doubled, inspect_history, value


def isleaf(t):
    return isinstance(t, int)


def all_trees(labels):
    if len(labels) == 1:
        return [labels[0]]
    return [(a,b) for k in range(1, len(labels))
            for a in all_trees(labels[:k]) for b in all_trees(labels[k:])]


def subtrees(tree):
    if isleaf(tree):
        return {tree}
    return {tree} | subtrees(tree[0]) | subtrees(tree[1])


def enum_signatures(S, budget):
    cells = tuple(sorted(subtrees(S), key=repr))
    index = {s: i for i, s in enumerate(cells)}
    zero = (0,) * len(cells)
    def unit(s):
        return tuple(int(i == index[s]) for i in range(len(cells)))
    def add(a,b):
        return tuple(x+y for x,y in zip(a,b))
    target = doubled(S)
    admissible = subtrees(target) | {None}
    @lru_cache(None)
    def table(s, d):
        ans = set()
        if d == 0:
            ans.add((None, zero, unit(s)))
            if isleaf(s):
                ans.add((s, zero, zero))
        # Literal speciation: the lineage splits into both daughters.
        if not isleaf(s):
            for i in range(d+1):
                for p, dp, lp in table(s[0], i):
                    for q, dq, lq in table(s[1], d-i):
                        g = q if p is None else p if q is None else (p,q)
                        if g in admissible:
                            ans.add((g, add(dp,dq), add(lp,lq)))
        # Literal duplication: both descendants stay at the same species cell.
        if d:
            for i in range(d):
                for p, dp, lp in table(s, i):
                    for q, dq, lq in table(s, d-1-i):
                        g = q if p is None else p if q is None else (p,q)
                        if g in admissible:
                            ans.add((g, add(unit(s),add(dp,dq)), add(lp,lq)))
        return frozenset(ans)
    total = []
    states = 0
    for d in range(budget+1):
        entries = table(S,d)
        states += len(entries)
        total.extend((ds,ls) for g,ds,ls in entries if g == target)
    return total, states


def signature_cost(ds,ls,d,l,c):
    # All same-cell matchings are legal; optimal matching size is local.
    matched = sum(min(x,y) for x,y in zip(ds,ls)) if c <= d+l else 0
    return d * (sum(ds)-matched) + l * (sum(ls)-matched) + c*matched


def run():
    comparisons = instances = states = signatures = 0
    weights = list(product(map(Fraction,(0,1,2,3)),map(Fraction,(0,1,3)),
                           map(Fraction,(0,'1/2',1,2,4))))
    per_tree = []
    for m in range(1,4):
        for S in all_trees(tuple(range(m))):
            sigs, count = enum_signatures(S,m+1)
            assert sigs
            states += count
            signatures += len(sigs)
            for ds, ls in sigs:
                assert sum(ds) >= m
                assert sum(ds) != m or sum(ls) == 0
                for d,l,c in weights:
                    expected = min(m*d,d+m*c)
                    assert signature_cost(ds,ls,d,l,c) >= expected
            for d,l,c in weights:
                actual = min(signature_cost(ds,ls,d,l,c) for ds,ls in sigs)
                candidate = solve(S,d,l,c)
                assert actual == min(m*d,d+m*c) == candidate['value']
                comparisons += 1
            instances += 1
            per_tree.append({'species':repr(S),'budget':m+1,'root_signatures':len(sigs),
                             'all_root_states':count})
    # Direct construction audit across arbitrary shapes and zero/positive weights.
    witnesses=0
    for m in range(1,8):
        for S in all_trees(tuple(range(m))):
            for d,l,c in ((Fraction(1),Fraction(1),Fraction(1,m)),
                          (Fraction(3),Fraction(0),Fraction(1)),
                          (Fraction(1),Fraction(4),Fraction(5)),
                          (Fraction(1),Fraction(1),Fraction(0))):
                out=solve(S,d,l,c)
                assert value(S,out['history'],out['pairing'],d,l,c)==min(m*d,d+m*c)
                witnesses+=1
    # Nonrecursive node-ID construction on a long caterpillar catches quadratic
    # path-address materialization and Python recursion-depth failures.
    large=0
    for i in range(1,10001):large=(large,i)
    out=solve(large,Fraction(1),Fraction(1),Fraction(1,10001))
    assert out['value']==2 and len(out['pairing'])==10001
    result={'status':'passed' ,'bounded_raw_history_instances':instances,
            'raw_root_states':states,'matching_signatures':signatures,
            'exact_optimum_comparisons':comparisons,'direct_witnesses':witnesses,'long_caterpillar_taxa':10001,
            'details':per_tree,
            'scope':'Finite tests corroborate; the universal proof is mathematical and source-reviewed Lean.'}
    print(json.dumps(result,indent=2))
    return result

if __name__=='__main__':
    run()
