"""Check native preprocessing and exact ancestral moment calculations."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from margin import Fork, Tip, moment_and_paths, report, weighted_presence


@cache
def shapes(leaves):
    if len(leaves) == 1:
        return (leaves[0],)
    positions = range(1,len(leaves))
    found = set()
    for i in positions:
        for selected in combinations(positions,i-1):
            a = frozenset((0,*selected))
            left = tuple(leaves[j] for j in range(len(leaves)) if j in a)
            right = tuple(leaves[j] for j in range(len(leaves)) if j not in a)
            for l,r in product(shapes(left),shapes(right)):
                found.add(tuple(sorted((l,r),key=repr)))
    return tuple(sorted(found,key=repr))


def unroot(tree):
    graph, labels = {}, {}

    def add(node):
        u = len(graph)
        graph[u] = set()
        if isinstance(node,str):
            labels[u] = node
        else:
            for child in node:
                v = add(child)
                graph[u].add(v)
                graph[v].add(u)
        return u

    add(tree)
    a,b = graph.pop(0)
    graph[a].remove(0)
    graph[b].remove(0)
    graph[a].add(b)
    graph[b].add(a)
    return graph, labels


def rooted(graph, labels, edge):
    tags, parents = {}, {}
    def contribution(a,b):
        return 0 if a.isdisjoint(b) else 1 + int(not a <= b) + int(not b <= a)

    def visit(u,p):
        parents[u] = p
        if u in labels:
            return {labels[u]},0
        a,b = (v for v in graph[u] if v != p)
        ls,lw = visit(a,u)
        rs,rw = visit(b,u)
        d = contribution(ls,rs)
        tags[u] = d>0
        return ls|rs,lw+rw+d

    a,b = edge
    left,lw = visit(a,b)
    right,rw = visit(b,a)
    parents[a] = parents[b] = 0
    d = contribution(left,right)
    tags[0] = d>0
    return lw+rw+d,tags,parents


def path(graph,a,b):
    items = [(a,None,(a,))]
    while items:
        u,p,sequence = items.pop()
        if u == b:
            return sequence
        items.extend((v,u,sequence+(v,)) for v in graph[u] if v!=p)
    raise AssertionError("disconnected graph")


def votes(graph,labels,tags,parents):
    def lca(leaves):
        chains = []
        for u in leaves:
            chain = [u]
            while u != 0:
                u = parents[u]
                chain.append(u)
            chains.append(chain)
        return next(u for u in chains[0] if all(u in c for c in chains[1:]))

    out = {}
    qrees = [q for q in combinations(labels,4) if len({labels[v] for v in q})==4]
    for q in qrees:
        if any(tags[lca(triple)] for triple in combinations(q,3)):
            continue
        minimal = {}
        for t in q[1:]:
            p = path(graph,q[0],t)
            for u,v in zip(p,p[1:]):
                minimal.setdefault(u,set()).add(v)
                minimal.setdefault(v,set()).add(u)
        a,b = [v for v,row in minimal.items() if len(row)==3]
        root = lca((a,b))
        quartet = min(((q[0],q[i],*tuple(q[j] for j in range(1,4) if j!=i))
                       for i in range(1,4)),
                      key=lambda z: len(path(graph,z[0],z[1]))+len(path(graph,z[2],z[3])))
        groups = frozenset((frozenset(labels[v] for v in quartet[:2]),
                            frozenset(labels[v] for v in quartet[2:])))
        key = (frozenset(labels[v] for v in q),root)
        if key in out:
            assert out[key] == groups
        out[key] = groups
    return out


def all_edges(tree):
    return {tuple(sorted((u,v))) for u in tree for v in tree[u]}


def expand(graph,labels,steps,rng):
    graph = {u:set(row) for u,row in graph.items()}
    labels = labels.copy()
    for _ in range(steps):
        a = rng.choice(sorted(labels))
        species = labels.pop(a)
        u = max(graph)+1
        v = u+1
        graph[a].update((u,v))
        graph[u],graph[v] = {a},{a}
        labels[u]=labels[v]=species
    return graph,labels


def check_reduction(tree,rng):
    graph,labels = unroot(tree)
    after,annot = expand(graph,labels,2,rng)
    edges = all_edges(graph)
    tests, interior, minima = 0,0,0
    logs = {e:rooted(graph,labels,e) for e in edges}
    minimum = min(info[0] for info in logs.values())
    expanded_min = minimum+2
    for e in all_edges(after):
        cost,tags,parents = rooted(after,annot,e)
        if e in edges:
            before,b_tags,b_parents = logs[e]
            assert cost == before+2
            assert votes(after,annot,tags,parents) == votes(graph,labels,b_tags,b_parents)
            minima += cost == expanded_min
            tests += 1
        else:
            assert cost>expanded_min
            interior += 1
    return tests, interior, minima


def geom(p,d):
    """Alternative exact moments obtained from M=1+Bernoulli(1-p)*M'."""
    from math import comb
    values = [F(1)]
    for s in range(1,d+1):
        values.append((1+(1-p)*sum(comb(s,j)*values[j] for j in range(1,s)))/p)
    return values


def main():
    rng = Random(117)
    outside=inside=minima=trees=0
    for leaves in ("ABCD","AABCD","AABBCD","AAABCD","AABCDE"):
        for tree in shapes(tuple(leaves)):
            a,b,c=check_reduction(tree,rng)
            outside+=a
            inside+=b
            minima+=c
            trees+=1

    moment_checks = 0
    tips = tuple(Tip(x,F(1)) for x in "abcd")
    selected = {x:1<<i for i,x in enumerate("abcd")}
    for p,q in product((F(1),F(3,4),F(17,20),F(999,1000)),repeat=2):
        a,b=Fork(tips[:2],p,F(1)),Fork(tips[2:],q,F(1))
        tree=Fork((a,b),F(1),F(1))
        g,_,_,_=moment_and_paths(tree,selected)
        x,y=geom(p,3),geom(q,3)
        assert g[31] == 2*x[3]*y[2]+2*x[2]*y[3]
        stem=Fork((Fork(tips[:2],F(1),F(1)),Fork(tips[2:],F(1),F(1))),p,F(1))
        g,_,_,_=moment_and_paths(stem,selected)
        assert g[31] == 4*geom(p,5)[5]
        moment_checks+=2
    weighted_checks=0
    for p,s in product((F(4,5),F(999,1000)),(F(1),F(1,5),F(1,101),F(1,10**9))):
        leaves=tuple(Tip(x,s) for x in "abcd")
        stem=Fork((Fork(leaves[:2],F(1),F(1)),Fork(leaves[2:],F(1),F(1))),p,p)
        exact=weighted_presence(stem,{x:s for x in "abcd"})
        lower=sum((4*k*p*(1-p)**(k-1)*(1-(1-s)**k)**4 for k in range(1,30)),F(0))
        tail=4*(1-p)**29*(29+1/p)
        assert lower<=exact<=lower+tail
        _,coefficient,aware=next(report(stem))
        assert aware>=coefficient*s**4
        weighted_checks+=1
    terminal=F(1,101)
    nodes=tuple(Tip(x,terminal) for x in "abcd")
    p=F(999,1000)
    tree=Fork((Fork(nodes[:2],p,p),Fork(nodes[2:],p,p)),F(1),F(1))
    q,m,a=next(report(tree))
    assert m>0 and a>0
    print(json.dumps({"arbitrary_core_gene_trees":trees,
                      "skeleton_root_cost_and_class_checks":outside,
                      "excluded_terminal_edge_roots":inside,
                      "minimum_root_class_equivalences":minima,
                      "exact_yule_mixed_moment_checks":moment_checks,
                      "independent_geometric_tail_checks":weighted_checks,
                      "critical_long_terminal_uniform_coefficient":str(m),
                      "critical_long_terminal_survival_aware_margin":str(a)},indent=2))


if __name__=="__main__":
    main()
