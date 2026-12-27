"""Independent tests of the joint network search and the critical gall grid."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import exp
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from joint_gall import continuous_solver, critical_grid
from joint_network import displayed_clusters, joint_search, networks, triplet_kernel
from unit_tail import UNIT, UnitValue
from verify import displayed_parents, graph_score, rooted_graph, triple_tree


def conditional_paths(parents, p, tail):
    """Expand all lineage routes in advance and scan occupied edges."""
    ret = [i for i, row in enumerate(parents) if len(row) == 2]
    routes = []
    for tip in range(len(parents)-3, len(parents)):
        options = []
        for bits in product((0,1), repeat=len(ret)):
            prob = F(1)
            choice = dict(zip(ret,bits))
            for v, b in choice.items():
                prob *= 1-p[v] if b else p[v]
            edges = set()
            v = tip
            while v:
                u = parents[v][choice.get(v,0)]
                edges.add((u,v))
                v = u
            options.append((edges, prob))
        routes.append(options)
    total = [F(0)]*3
    for realization in product(*routes):
        paths, mass = zip(*realization)
        live = mass[0]*mass[1]*mass[2]
        for e in sorted(set.union(*paths), key=lambda e:e[1], reverse=True):
            group = [i for i,path in enumerate(paths) if e in path]
            if len(group) == 3:
                event = live * (1-tail[e]**3)
                for k in range(3):
                    total[k] += event / 3
                live -= event
            elif len(group) == 2:
                event = live * (1-tail[e])
                total[3-sum(group)] += event
                live -= event
        for k in range(3):
            total[k] += live/3
    return tuple(total)


def graph_checks(stats):
    for rank in range(3):
        for j, graph in enumerate(networks(3, rank)):
            assert len(graph) == 5 + 2*rank
            deg = Counter(x for row in graph for x in row)
            assert deg[0] == 2
            for v in range(1,len(graph)):
                ps = graph[v]
                assert len(set(ps)) == len(ps) and all(u < v for u in ps)
                if v < len(graph)-3:
                    assert (len(ps),deg[v]) in ((1,2),(2,1))
                else:
                    assert (len(ps),deg[v]) == (1,0)
            p = {v:F((v%4)+1,5) for v, row in enumerate(graph) if len(row) == 2}
            assert len(p) == rank
            tails = {(u,v): F((u+v)%7,6) for v,row in enumerate(graph) for u in row}
            tips = tuple(range(len(graph)-3,len(graph)))
            actual = triplet_kernel(graph, p, tails)(tips)
            assert sum(actual) == 1 and min(actual) >= 0
            assert actual == conditional_paths(graph, p, tails)
            if j % 7 == 0:
                near = {v:g+F(1,50) for v,g in p.items()}
                other = triplet_kernel(graph, near, tails)(tips)
                assert all(abs(x-y) <= F(3*rank,50) for x,y in zip(actual, other))
            stats["route_comparisons"] += 1
    graph = ((), (0,), (0,1), (2,), (1,), (3,), (3,))
    def score(p):
        return triplet_kernel(graph, {2:p}, F(1,2))((4,5,6))
    assert score(0) == score(1) == (F(5,6), F(1,12), F(1,12))
    assert score(F(1,2)) == (F(17,24),F(7,48),F(7,48))
    stats["independent_cherry_outgroup"] = str(score(F(1,2))[0])


def optimizer_checks(stats):
    labels = (0,1,2)
    data = {labels:{0:4,1:2,2:1}}
    def eligible(graph, choice, p):
        return frozenset((1,2)) in displayed_clusters(choice, labels)
    got = joint_search(labels, data, 1, (F(1,3),F(2,3)), allowed=eligible)
    exact = got[0]
    assert isinstance(exact, UnitValue)
    assert eligible(*got[1:])
    assert joint_search(labels, data, 1, (F(1,3),), allowed=eligible)[0] == exact
    assert joint_search(labels, data, 1, (F(1,2),), allowed=lambda *_:False) is None
    checks = []
    for n in (8,12,20):
        lo, hi = UNIT.enclosure(n)
        assert float(lo) <= exp(-1) <= float(hi)
        a,b = exact.enclosure(n)
        rational = joint_search(labels, data, 1, (F(1,3),F(2,3)), tail=lo, allowed=eligible)
        assert a <= rational[0] <= b
        checks.append((a,b))
    assert checks[0][0] < checks[-1][0] < checks[-1][1] < checks[0][1]
    delta = F(1,10**50)
    assert exact - delta < exact < exact + delta
    assert (UNIT-1)**2 == UNIT*UNIT - 2*UNIT + 1
    assert F(367879,10**6) < UNIT < F(367880,10**6)
    stats["unit_score_coefficients"] = [str(c) for c in exact.coeff]


def continuous_checks(stats):
    taxa = (0,1,2,3)
    triples = list(combinations(taxa,3))
    counts = dict(zip(triples, ({0:3,1:2,2:1}, {0:4,1:2,3:1},
                                 {0:1,2:5,3:3}, {1:4,2:5,3:1})))
    for eps in (F(1), F(1,10), F(1,3)):
        best = F(0)
        for h in taxa:
            for order in permutations(x for x in taxa if x != h):
                for k in range(4):
                    graph = rooted_graph(h,order[:k],order[k:])
                    out = [tuple(triple_tree(displayed_parents(graph,i),t,{})[0]
                                 for t in triples) for i in (0,1)]
                    a,b = [sum(counts[t][x] for t,x,y in zip(triples,out[i],out[1-i]) if x != y)
                           for i in (0,1)]
                    g = F(0) if eps == 1 or not a+b else min(F(1),max(
                        F(0), ((1-eps/3)*a/(a+b) - eps/3)/(1-eps)))
                    best = max(best,graph_score(triples,out,counts,eps,g))
        result = continuous_solver(taxa,counts,eps)
        assert best == result[0]
        stats["saturated_optima"] += 1
        if eps == F(1,10):
            stats["optimal_inheritance"] = str(result[-1])
    assert continuous_solver(taxa,{},F(1,4))[0] == 1
    assert set(critical_grid(taxa,{},F(1,4))) == {0,1}


if __name__ == "__main__":
    stats = Counter()
    graph_checks(stats)
    optimizer_checks(stats)
    continuous_checks(stats)
    print(json.dumps(dict(stats), indent=2, sort_keys=True))
