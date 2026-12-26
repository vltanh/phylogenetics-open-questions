#!/usr/bin/env python3
"""Independent exact tests of the unrooted MDC hull reduction.

No numerical approximation and no external dependencies.  This executable is
research evidence, not a replacement for a general proof or a Lean certificate.
"""

from collections import defaultdict
from functools import cache
from itertools import combinations
import argparse
import json
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from algorithm import all_species_scores, root_gene_for_split, reconcile


def node(a, b):
    return tuple(sorted((a, b), key=repr))


@cache
def topologies(labels):
    if len(labels) == 1:
        return (labels[0],)
    out = []
    first, rest = labels[0], labels[1:]
    for size in range(len(rest)):
        for others in combinations(rest, size):
            left = (first,) + others
            right = tuple(x for x in rest if x not in others)
            for a in topologies(left):
                for b in topologies(right):
                    out.append(node(a, b))
    return tuple(out)


@cache
def mask(t):
    return 1 << t if isinstance(t, int) else mask(t[0]) | mask(t[1])


@cache
def clades(t):
    return (mask(t),) if isinstance(t, int) else (mask(t),) + clades(t[0]) + clades(t[1])


@cache
def cover(t, a):
    if mask(t) & ~a == 0:
        return 1
    if isinstance(t, int):
        return 0
    return cover(t[0], a) + cover(t[1], a)


def dc(g, s):
    return sum(cover(g, a) - 1 for a in clades(s)[1:])


def unrooted_groups(n):
    full = (1 << n) - 1
    groups = defaultdict(list)
    for t in topologies(tuple(range(n))):
        signature = frozenset(min(a, full ^ a) for a in clades(t)[1:])
        groups[signature].append(t)
    assert all(len(v) == 2*n-3 for v in groups.values())
    return list(groups.values())


def adjacency(t):
    adj = defaultdict(set)
    labels = {}
    counter = 0

    def build(x):
        nonlocal counter
        u = counter
        counter += 1
        if isinstance(x, int):
            labels[u] = x
        else:
            for y in x:
                v = build(y)
                adj[u].add(v)
                adj[v].add(u)
        return u

    root = build(t)
    a, b = adj.pop(root)
    adj[a].remove(root)
    adj[b].remove(root)
    adj[a].add(b)
    adj[b].add(a)
    return dict(adj), labels


def rootings(adj, labels):
    def descend(u, p):
        if u in labels:
            return labels[u]
        children = [descend(v, u) for v in adj[u] if v != p]
        assert len(children) == 2
        return node(*children)
    return {(u, v): node(descend(u, v), descend(v, u))
            for u in adj for v in adj[u] if u < v}


def directed_masks(adj, labels):
    @cache
    def side(p, u):
        if u in labels:
            return 1 << labels[u]
        result = 0
        for v in adj[u]:
            if v != p:
                result |= side(u, v)
        return result
    return {(p, u): side(p, u) for p in adj for u in adj[p]}


def hull_by_edges(adj, labels, b):
    """Count original unrooted edges with a selected leaf on both sides."""
    sides = directed_masks(adj, labels)
    return sum(bool(b & sides[u, v]) and bool(b & sides[v, u])
               for u in adj for v in adj[u] if u < v)



def check(n):
    groups = unrooted_groups(n)
    full = (1 << n)-1
    rooted_species = topologies(tuple(range(n)))
    hull_checks = 0
    score_checks = 0
    for gs in groups:
        gadj, glabels = adjacency(gs[0])
        actual_roots = rootings(gadj, glabels)
        assert set(actual_roots.values()) == set(gs)
        minimum = {}
        for a in range(1, full):
            k = min(cover(g, a) for g in gs)
            h = hull_by_edges(gadj, glabels, full ^ a)
            assert k == h-2*(full ^ a).bit_count()+3, (gs[0], a, k, h)
            minimum[a] = k
            hull_checks += 1
        for s in rooted_species:
            lower = sum(minimum[a]-1 for a in clades(s)[1:])
            literal = min(dc(g, s) for g in gs)
            assert lower == literal, (gs[0], s, lower, literal)
            score_checks += 1
        for ss in groups:
            sadj, slabels = adjacency(ss[0])
            scores, merger = all_species_scores(gadj, glabels, sadj, slabels)
            for edge, s in rootings(sadj, slabels).items():
                assert scores[edge] == min(dc(g, s) for g in gs)
                marked = {x for x in range(n) if mask(s[0]) & (1 << x)}
                g_edge = root_gene_for_split(gadj, glabels, marked)
                assert dc(actual_roots[g_edge], s) == scores[edge]
    return {"taxa": n, "unrooted_trees": len(groups), "hull_identities": hull_checks,
            "literal_reconciliation_scores": score_checks,
            "fast_all_root_pair_instances": len(groups)**2}


def pendant_counterexample():
    a,b,c,d,e,f,g,h = range(8)
    G=node(node(node(a,b),node(c,d)),node(node(e,f),node(g,h)))
    S=node(node(node(a,c),node(b,d)),node(node(e,g),node(f,h)))
    gr=rootings(*adjacency(G))
    sr=rootings(*adjacency(S))
    best=min(dc(x,y) for x in gr.values() for y in sr.values())
    common=[]
    for label in range(8):
        x=next(t for t in gr.values() if label in t)
        y=next(t for t in sr.values() if label in t)
        common.append(dc(x,y))
    assert best==4 and min(common)==5
    fast,_=all_species_scores(*adjacency(G),*adjacency(S))
    assert min(fast.values())==best
    def strings(t):
        return chr(97+t) if isinstance(t,int) else [strings(t[0]),strings(t[1])]
    result = reconcile(strings(G), strings(S))
    assert result["extra_lineages"] == 4
    return {"taxa": 8, "optimal": best, "common_pendant_scores": common}


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--max-taxa",type=int,default=6)
    args=parser.parse_args()
    for n in range(3,args.max_taxa+1):
        print(json.dumps(check(n)),flush=True)
    print(json.dumps({"pendant_shortcut_counterexample":pendant_counterexample()}))
