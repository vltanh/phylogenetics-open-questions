#!/usr/bin/env python3
"""Independent exact graph restrictions, closure, orders, and solver checks."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
from random import Random
import json

from solve import normalize, solve, solve_branch_bound, score, upper_bound


def flatten(n):
    if n[0] == "leaf": return [n[1]]
    return [x for child in n[1] for x in flatten(child)]


def displays(n, a, b, c):
    if n[0] == "leaf": return False
    groups = [set(flatten(t)) for t in n[1]]
    pos = [next(i for i, g in enumerate(groups) if x in g) for x in (a,b,c)]
    if pos[0] == pos[1] == pos[2]: return displays(n[1][pos[0]], a,b,c)
    return n[0] == "cycle" and (pos[0] < pos[1] < pos[2] or pos[2] < pos[1] < pos[0])


def build_graph(tree):
    adj = {}; labels = {}; next_id = 0
    def vertex(label=None):
        nonlocal next_id
        v = next_id; next_id += 1; adj[v] = set()
        if label is not None: labels[label] = v
        return v
    def edge(a,b): adj[a].add(b); adj[b].add(a)
    def rec(n):
        if n[0] == "leaf": return vertex(n[1])
        root = vertex()
        if n[0] == "fork":
            for child in n[1]: edge(root, rec(child))
        else:
            ports = [root] + [vertex() for _ in n[1]]
            for i,p in enumerate(ports): edge(p, ports[(i+1)%len(ports)])
            for p, child in zip(ports[1:], n[1]): edge(p, rec(child))
        return root
    root = rec(tree); anchor = vertex("rho"); edge(root, anchor)
    assert all(len(adj[v]) == (1 if v in labels.values() else 3) for v in adj)
    return adj, labels


def restrict_graph(adj, labels, selected):
    """Take the union of simple paths and suppress degree-two vertices and parallel edges."""
    keep = set()
    for start, goal in combinations([labels[x] for x in selected], 2):
        def dfs(v, path):
            if v == goal:
                keep.update(frozenset(e) for e in zip(path, path[1:]))
            else:
                for w in adj[v]:
                    if w not in path: dfs(w, path+[w])
        dfs(start, [start])
    out = {}
    for e in keep:
        a,b = tuple(e); out.setdefault(a,set()).add(b); out.setdefault(b,set()).add(a)
    taxa = {labels[x] for x in selected}
    while True:
        hit = next((v for v in out if v not in taxa and len(out[v]) == 2), None)
        if hit is None: break
        a,b = out[hit]
        out[a].remove(hit); out[b].remove(hit); del out[hit]
        out[a].add(b); out[b].add(a)  # parallel edges suppressed
    return out


def raw_cycle_display(adj, labels, a,b,c):
    selected = ["rho", a,b,c]
    g = restrict_graph(adj,labels,selected)
    leaves = {labels[x] for x in selected}
    core = set(g)-leaves
    if len(core) != 4 or any(len(g[v]) != 3 for v in core): return False
    port = {x:next(iter(g[labels[x]])) for x in selected}
    if len(set(port.values())) != 4: return False
    return all(port[y] in g[port[x]] for x,y in zip(selected,selected[1:]+selected[:1]))


def random_cactus(taxa, rng):
    if len(taxa) == 1: return ("leaf",taxa[0])
    shuffled = list(taxa); rng.shuffle(shuffled)
    k = rng.randint(2,len(taxa))
    cuts = sorted(rng.sample(range(1,len(taxa)),k-1))
    bounds = [0,*cuts,len(taxa)]
    children = [random_cactus(shuffled[a:b],rng) for a,b in zip(bounds,bounds[1:])]
    kind = "cycle" if k>2 or rng.randrange(2) else "fork"
    return (kind,children)


def cycle_q(order):
    return frozenset(frozenset((a,b)) for a,b in zip(order,order[1:]+order[:1]))


def verify_certificate(out, data):
    graph=out["network"]
    assert len(graph["vertices"])==len(set(graph["vertices"]))
    adj={v:set() for v in graph["vertices"]}
    for a,b in graph["edges"]:
        assert a!=b and b not in adj[a]
        adj[a].add(b);adj[b].add(a)
    labels={label:node for node,label in graph["leaf_labels"].items()}
    assert set(labels)==set(data["taxa"])
    assert all(len(adj[v])==(1 if v in labels.values() else 3) for v in adj)
    _,cs,_=normalize(data)
    for a,b,c,_,i in cs:
        assert raw_cycle_display(adj,labels,a,b,c)==(i in out["satisfied_constraints"])


def main():
    rng = Random(201803)
    graph_cases = 0; graph_queries = 0
    for size in range(3,9):
        for _ in range(40):
            n = random_cactus(list(range(size)),rng)
            adj,labels = build_graph(n)
            order = flatten(n); rank = {x:i for i,x in enumerate(order)}
            for triple in combinations(range(size),3):
                for mid in triple:
                    a,c = [x for x in triple if x != mid]
                    actual = raw_cycle_display(adj,labels,a,mid,c)
                    predicted = displays(n,a,mid,c)
                    assert actual == predicted
                    if predicted: assert rank[a]<rank[mid]<rank[c] or rank[c]<rank[mid]<rank[a]
                    graph_queries += 1
            graph_cases += 1

    triples = [((i+1)%7,i,(i+3)%7) for i in range(7)]
    data = {"taxa":["rho",*range(7)],"anchor":"rho",
            "constraints":[{"order":["rho",*t]} for t in triples]}
    root = Path(__file__).parent
    assert json.loads((root/"fano.json").read_text()) == data
    _,constraints,_ = normalize(data)
    histogram = Counter(); graph_fano = 0
    for order in permutations(range(7)):
        exact = int(score(order,constraints)); histogram[exact] += 1
        assert exact <= 5
        # Independently construct a cycle and restrict every input quartet.
        n = ("cycle",[("leaf",x) for x in order])
        adj,labels = build_graph(n)
        raw = sum(raw_cycle_display(adj,labels,*t) for t in triples)
        assert raw == exact; graph_fano += 7
    assert max(histogram)==5 and histogram[5]==154
    assert score((0,4,1,3,2,5,6),constraints)==5
    result = solve(data)
    assert result["retained_weight"]=="5" and not result["compatible"]
    verify_certificate(result,data)
    assert json.loads((root/"fano-solution.json").read_text()) == result

    family = {cycle_q([7,*t]) for t in triples}
    supports = [set([7,*t]) for t in triples]
    assert len(family)==7 and len({frozenset(s) for s in supports})==7
    assert all(len(a & b)==2 for a,b in combinations(supports,2))
    # Literal CL3, with every ordered five-tuple tested independently.
    tested = fired = 0
    for a,b,c,d,e in permutations(range(8),5):
        tested += 1
        if cycle_q([a,b,c,d]) in family and cycle_q([e,a,c,d]) in family:
            fired += 1; assert cycle_q([a,b,d,e]) in family
    assert fired==0

    solver_cases = bound_cases = 0
    for size in range(3,8):
        for _ in range(20):
            rows=[]
            for support in combinations(range(size),3):
                if rng.random()<0.6:
                    triple=list(support); rng.shuffle(triple)
                    rows.append({"order":["rho",*triple],"weight":str(Fraction(rng.randrange(1,8),rng.randrange(1,5)))})
            d={"taxa":["rho",*range(size)],"anchor":"rho","constraints":rows}
            variables,cs,_=normalize(d)
            exact=max(score(p,cs) for p in permutations(variables))
            out=solve(d); assert Fraction(out["retained_weight"])==exact
            independent=solve_branch_bound(d)
            assert Fraction(independent["retained_weight"])==exact
            assert score(tuple(out["circular_order"][1:]),cs)==exact
            verify_certificate(out,d)
            solver_cases+=1
            if size<=5:
                for k in range(size+1):
                    prefix=tuple(variables[:k]);rest=variables[k:]
                    actual=max(score(prefix+p,cs) for p in permutations(rest))
                    assert actual<=upper_bound(prefix,cs)
                    bound_cases+=1
    mixed={"taxa":["rho",1,"1",2],"anchor":"rho","constraints":[{"order":["rho",1,"1",2]}]}
    verify_certificate(solve(mixed),mixed)
    summary={"status":"passed","random_raw_cactus_graphs":graph_cases,
             "independent_graph_restrictions":graph_queries,
             "fano_orders":5040,"fano_graph_restrictions":graph_fano,
             "fano_score_histogram":dict(sorted(histogram.items())),
             "literal_CL3_ordered_five_tuples":tested,"CL3_applications":fired,
             "weighted_solver_cases":solver_cases,"prefix_bound_checks":bound_cases,
             "output_graph_certificates":solver_cases+2,"mixed_numeric_string_label_case":True}
    assert json.loads((root/"results.json").read_text()) == json.loads(json.dumps(summary))
    inconsistent = {**data, "constraints":[dict(r,weight="0") for r in data["constraints"]]}
    reversed_order = {"taxa":["rho",0,1,2],"anchor":"rho",
                      "constraints":[{"order":["rho",0,2,1],"weight":"0"}]}
    for routine in (solve,solve_branch_bound):
        assert not routine(inconsistent)["compatible"]
        out = routine(reversed_order)
        assert out["compatible"] and out["satisfied_constraints"] == [0]
    print(json.dumps(summary,indent=2))


if __name__=="__main__":main()
