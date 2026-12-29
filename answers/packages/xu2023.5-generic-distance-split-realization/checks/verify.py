#!/usr/bin/env python3
"""Independent exact finite checks.

Checks the separator table and a nonplanar binary network,
enumerating all parental switchings, leaf paths and quartet pair sums.
"""
from fractions import Fraction as F
from itertools import product, combinations
import json
from pathlib import Path

EDGES = [(6,7),(7,2),(7,8),(6,9),(5,10),(9,10),(10,11),(11,0),
         (8,12),(12,3),(11,12),(5,13),(13,6),(14,4),(13,14),(8,15),
         (15,14),(9,16),(16,1),(15,16)]
HYBRIDS = [10,12,14,16]
GAMMA = [F(1,3),F(2,5),F(3,7),F(4,9)]
U, V = {8,9,13}, {10,6,15}
K33_PATHS = [[6,9],[9,10],[13,6],[8,15],[8,7,6],[10,5,13],
             [8,12,11,10],[13,14,15],[9,16,15]]


def connected(vertices, edges):
    if not vertices:
        return True
    seen, todo = {min(vertices)}, [min(vertices)]
    while todo:
        u = todo.pop()
        for a,b in edges:
            v = b if a == u else a if b == u else None
            if v is not None and v in vertices and v not in seen:
                seen.add(v)
                todo.append(v)
    return seen == set(vertices)


def path_edges(edges, start, end):
    todo = [(start, [])]
    seen = {start}
    while todo:
        u, path = todo.pop()
        if u == end:
            return path
        for e in edges:
            a,b = e
            v = b if a == u else a if b == u else None
            if v is not None and v not in seen:
                seen.add(v)
                todo.append((v, path+[e]))
    raise AssertionError('Disconnected switching')


def main():
    # This enumerates all 32 colorings, all 3 legal witnesses, and all 5 conclusions.
    legal_triggers = 0
    for c in product((False,True), repeat=5):
        crossing = [sum(c[j] for j in range(5) if j != i) == 2 for i in range(5)]
        for k in (1,2,3):
            premise = not crossing[0] and not crossing[4] and (
                not crossing[k] or c[0] != c[4])
            if premise:
                legal_triggers += 1
                assert not any(crossing)

    nodes = set(range(17))
    parents = {v: [u for u,z in EDGES if z == v] for v in nodes}
    children = {u: [v for z,v in EDGES if z == u] for u in nodes}
    assert [v for v in nodes if not parents[v]] == [5]
    assert all((len(parents[v]),len(children[v])) == (1,0) for v in range(5))
    assert (len(parents[5]),len(children[5])) == (0,2)
    assert all((len(parents[v]),len(children[v])) == (2,1) for v in HYBRIDS)
    assert all((len(parents[v]),len(children[v])) == (1,2)
               for v in nodes-set(range(6))-set(HYBRIDS))
    order, remaining = [], set(nodes)
    while remaining:
        ready = sorted(v for v in remaining if all(u in order for u in parents[v]))
        assert ready, 'A directed cycle exists'
        order.extend(ready)
        remaining.difference_update(ready)
    core = nodes-set(range(5))
    core_edges = [(a,b) for a,b in EDGES if a in core and b in core]
    assert connected(core, core_edges)
    for removed in core:
        assert connected(core-{removed}, [(a,b) for a,b in core_edges
                                          if removed not in (a,b)])
    assert len(core_edges)-len(core)+1 == 4
    # A literal subdivision of K_{3,3}, not a layout-based planarity guess.
    internal, represented_pairs = set(), set()
    undirected = {frozenset(e) for e in EDGES}
    for path in K33_PATHS:
        assert all(frozenset(e) in undirected for e in zip(path,path[1:]))
        assert len(set(path)) == len(path)
        a,b = path[0],path[-1]
        if a in V:
            a,b = b,a
        assert a in U and b in V
        represented_pairs.add((a,b))
        assert not (set(path[1:-1]) & (U | V | internal))
        internal.update(path[1:-1])
    assert represented_pairs == set(product(U,V))
    # Tree-edge lengths 1,2,... in the listed edge order. Hybrid lengths are zero.
    lengths = {e:F(i+1) if e[1] not in HYBRIDS else F(0) for i,e in enumerate(EDGES)}
    quartets = list(combinations(range(5),4))
    taxon_pairs = list(combinations(range(5),2))
    mean_distances = {pair:F(0) for pair in taxon_pairs}
    support = {q:set() for q in quartets}
    means = {q:[F(0)]*3 for q in quartets}
    witnesses = {q:{} for q in quartets}
    total_weight = F(0)
    middle_tree_edge_checks = 0
    for state in product((False,True),repeat=4):
        chosen = {h:parents[h][int(z)] for h,z in zip(HYBRIDS,state)}
        edges = [e for e in EDGES if e[1] not in HYBRIDS or e[0] == chosen[e[1]]]
        weight = F(1)
        for z,g in zip(state,GAMMA):
            weight *= g if z else 1-g
        assert weight > 0 and connected(nodes,edges) and len(edges) == len(nodes)-1
        total_weight += weight
        for pair in taxon_pairs:
            mean_distances[pair] += weight*sum(lengths[e] for e in path_edges(edges,*pair))
        for q in quartets:
            a,b,c,d = q
            pairings = [((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))]
            coeffs, sums = [], []
            for pairing in pairings:
                coeff = {e:0 for e in EDGES}
                for x,y in pairing:
                    for e in path_edges(edges,x,y):
                        coeff[e] += 1
                coeffs.append(coeff)
                sums.append(sum(coeff[e]*lengths[e] for e in EDGES))
            top = min(range(3), key=sums.__getitem__)
            other = [i for i in range(3) if i != top]
            assert sums[top] < sums[other[0]] == sums[other[1]]
            middle = {e:F(coeffs[other[0]][e]-coeffs[top][e],2) for e in EDGES}
            assert all(v in (0,1) for v in middle.values())
            assert any(middle[e] == 1 and e[1] not in HYBRIDS for e in EDGES)
            assert all(coeffs[other[1]][e] == coeffs[top][e]+2*middle[e] for e in EDGES)
            middle_tree_edge_checks += 1
            support[q].add(top)
            for i in range(3):
                means[q][i] += weight*sums[i]
            for i,j in combinations(range(3),2):
                if top in (i,j):
                    assert sums[i] != sums[j]
                    witnesses[q][(i,j)] = list(map(int,state))
        # Boundary specialization really is a point mass, for every switching.
        for other in product((False,True),repeat=4):
            boundary_weight = 1
            for z,g in zip(other,state):
                boundary_weight *= int(g) if z else 1-int(g)
            assert boundary_weight == int(other == state)
    assert total_weight == 1
    assert all(len(v) >= 2 for v in support.values())
    assert all(len(set(v)) == 3 for v in means.values())
    assert all(len(v) == 3 for v in witnesses.values())
    # Deterministic robustness on a perturbed full distance matrix from this graph.
    delta = min(abs(s[i]-s[j]) for s in means.values()
                for i,j in combinations(range(3),2) if s[i] != s[j])
    epsilon = delta/16
    estimated_distances = {pair:d+(-1 if i % 2 else 1)*epsilon
                           for i,(pair,d) in enumerate(mean_distances.items())}
    robust_comparisons = 0
    for q in quartets:
        a,b,c,d = q
        pairings = [((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))]
        estimates = [sum(estimated_distances[pair] for pair in ps) for ps in pairings]
        assert all(abs(estimates[i]-means[q][i]) <= 2*epsilon for i in range(3))
        for i,j in product(range(3),repeat=2):
            assert (abs(estimates[i]-estimates[j]) <= 4*epsilon) == (means[q][i] == means[q][j])
            if means[q][i] < means[q][j]:
                assert estimates[i] < estimates[j]
            robust_comparisons += 1
    # Include true equal larger sums, equal smaller sums, and all-distinct cases.
    for sums in ((2,5,5),(2,2,5),(2,4,5)):
        eps = F(1,16)
        for signs in product((-1,1),repeat=3):
            estimates = [F(sums[i])+2*eps*signs[i] for i in range(3)]
            for i,j in product(range(3),repeat=2):
                assert (abs(estimates[i]-estimates[j]) <= 4*eps) == (sums[i] == sums[j])
                if sums[i] < sums[j]:
                    assert estimates[i] < estimates[j]
                robust_comparisons += 1
    # Thus no nontrivial split passes all its crossing quartets. DST is the star.
    for a,b in combinations(range(5),2):
        rest = sorted(set(range(5))-{a,b})
        assert any(len(set(means[tuple(sorted((a,b,c,d)))])) == 3
                   for c,d in combinations(rest,2))
    # Xu and Ané, Example 1.
    t1=t2=t5=F(1)
    g3=g4=g6=g7=F(1,2)
    u=g3*t1+g4*t2
    v=g3*t2+g4*t1+t5
    Sa=g6*u+g7*(2*(g3*t1+g4*t2)+v)
    Sb=g6*(u+2*(g4*t1+t5))+g7*(2*g3*t1+v)
    Sc=g6*(u+2*(g4*t1+t5))+g7*(2*g4*t2+v)
    assert (Sa,Sb,Sc) == (F(5,2),F(7,2),F(7,2))
    return {
        'status':'passed', 'arithmetic':'exact rational',
        'colorings':32, 'legal_color_rule_triggers':legal_triggers,
        'deterministic_robustness':{'graph_minimum_nonzero_gap':str(delta),
          'graph_distance_error':str(epsilon),'threshold':str(4*epsilon),
          'comparisons_checked':robust_comparisons,
          'equal_larger_and_equal_smaller_sum_cases':'passed'},
        'binary_nonplanar_network':{'vertices':17,'taxa':5,'hybrids':4,'level':4,
          'topological_order':order,'edges':EDGES,'k33_branch_sets':[sorted(U),sorted(V)],
          'k33_paths':K33_PATHS,'switchings':16,'hybrid_lengths':0,
          'gamma':[str(x) for x in GAMMA],'tree_edge_length_rule':'listed edge index + 1',
          'middle_path_tree_edge_certificates':middle_tree_edge_checks,
          'quartets':[{'taxa':list(q),'topology_support':sorted(support[q]),
              'mean_pair_sums':[str(x) for x in means[q]],
              'boundary_witnesses':{str(k):s for k,s in witnesses[q].items()}}
              for q in quartets], 'distance_split_tree':'five-leaf star'},
        'known_xu_ane_cancellation':{'t1':1,'t2':1,'t5':1,'gamma3':'1/2',
          'gamma7':'1/2','pair_sums_minus_common_pendant_sum':[str(Sa),str(Sb),str(Sc)],
          'common_C_minus_S0':'3/2','pair_sums_minus_C':['1','2','2'],
          'split':'oa|bc','source':'Xu and Ané (2023), Example 1 and Figure 9'}
    }


if __name__ == '__main__':
    from bridge import check
    computed = main()
    computed["bridge_obstruction"] = check()
    expected = Path(__file__).with_name("verification.json")
    assert json.loads(json.dumps(computed)) == json.loads(expected.read_text())
    print("PASS exact switchings, splits, cut inequalities, separator table and margin tests")
