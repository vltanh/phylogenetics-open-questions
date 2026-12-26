#!/usr/bin/env python3
"""Reference full-edge, quartet-first, and expected Poisson-collapse weights.
Input JSON: {"edges": [["u","v",length], ...], "taxa": ["a","b",...]}
No sequence inference, confidence calibration, or species-tree optimizer is supplied.
"""
import argparse,itertools,json,math,sys
from collections import defaultdict


def validate(tree):
    edges=tree['edges']; taxa=tree['taxa']; graph=defaultdict(list)
    if len(taxa)!=len(set(taxa)) or len(taxa)<4: raise ValueError('need at least four distinct taxa')
    for u,v,l in edges:
        if u==v or not math.isfinite(l) or l<0: raise ValueError('invalid edge')
        graph[u].append(v);graph[v].append(u)
    if len(edges)!=len(graph)-1: raise ValueError('input must be a tree')
    seen=set(); stack=[next(iter(graph))]
    while stack:
        u=stack.pop()
        if u in seen:continue
        seen.add(u);stack.extend(graph[u])
    if seen!=set(graph):raise ValueError('disconnected input')
    if any(t not in graph or len(graph[t])!=1 for t in taxa):raise ValueError('taxa must label distinct leaves')
    if any(len(ns)==1 and u not in taxa for u,ns in graph.items()):raise ValueError('all leaves must be named taxa')
    return graph


def edge_sides(tree):
    graph=validate(tree);taxa=set(tree['taxa']);out=[]
    for u,v,l in tree['edges']:
        seen={v};stack=[u]
        while stack:
            w=stack.pop()
            if w in seen:continue
            seen.add(w);stack.extend(graph[w])
        side=(seen-{v})&taxa
        out.append((side,taxa-side,l))
    return out


def quartet_path(tree,quartet):
    q=set(quartet); path=[]; split=None
    for left,right,l in edge_sides(tree):
        a=tuple(sorted(q&left));b=tuple(sorted(q&right))
        if len(a)==len(b)==2:
            pair=tuple(sorted((a,b)))
            if split is not None and pair!=split:raise AssertionError('incompatible path edges')
            split=pair;path.append(l)
    return split,path


def weights(tree,kind='poisson',parameter=1.0):
    if not math.isfinite(parameter) or parameter<0:raise ValueError('parameter must be finite and nonnegative')
    if kind=='full-threshold' and any(len(ns)==2 for ns in validate(tree).values()):
        raise ValueError('full-threshold requires the full unrooted tree with its degree-two root already suppressed')
    for q in itertools.combinations(sorted(tree['taxa']),4):
        split,path=quartet_path(tree,q)
        total=math.fsum(path)
        w=0.0 if split is None else (-math.expm1(-parameter*total) if kind=='poisson' else
            float(max(path)>=parameter) if kind=='full-threshold' else float(total>=parameter))
        yield {'quartet':q,'split':split,'internal_path':path,'internal_length':total,'weight':w}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input');ap.add_argument('--mode',choices=['poisson','threshold','full-threshold'],default='poisson')
    ap.add_argument('--parameter',type=float,default=1.0)
    ns=ap.parse_args()
    with open(ns.input) as f:tree=json.load(f)
    print(json.dumps(list(weights(tree,ns.mode,ns.parameter)),indent=2))

if __name__=='__main__':main()
