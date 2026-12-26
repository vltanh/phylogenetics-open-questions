#!/usr/bin/env python3
"""Independent exact checks of the manuscript's finite formulas and certificate."""
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path

from star_certificate import certificate, fit_star, compatible


def split_vector(n, a):
    return [Q((i in a) != (j in a)) for i, j in combinations(range(n), 2)]


def from_vector(n, values):
    d = [[Q(0)]*n for _ in range(n)]
    for (i, j), v in zip(combinations(range(n), 2), values):
        d[i][j] = d[j][i] = v
    return d


def inner(x, y):
    return sum(a*b for a, b in zip(x, y))


def residual_vector(n, a):
    _, r, _ = fit_star(from_vector(n, split_vector(n, a)))
    return [r[i][j] for i, j in combinations(range(n), 2)]


def gram_formula(x, y, z, w):
    n = x+y+z+w
    return Q(2*((x*w-y*z)**2-x*w*(x+w-1)-y*z*(y+z-1)), (n-1)*(n-2))


def metrics(e):
    a = [{0,1,2,3}, {0,1}, {2,3}, {4,5}, {6,7}]
    b = [{0,4,5,6}, {0,4}, {5,6}, {1,2}, {3,7}]
    av = list(map(lambda s: split_vector(8, s), a))
    bv = list(map(lambda s: split_vector(8, s), b))
    d = [2+av[0][k]+e*sum(v[k] for v in av[1:]) for k in range(28)]
    c = [Q(5,2)+bv[0][k]/8+e*sum(v[k] for v in bv[1:]) for k in range(28)]
    return a, b, d, c


def tree_graph(e, wrong=False):
    # Vertices 8 and 9 are endpoints of the central edge, 10..13 cherry nodes.
    cherries = [(0,4),(5,6),(1,2),(3,7)] if wrong else [(0,1),(2,3),(4,5),(6,7)]
    p = Q(5,4) if wrong else Q(1)
    graph = {i: [] for i in range(14)}
    edges = [(8,9,Q(1,8) if wrong else Q(1))]
    for k, (i,j) in enumerate(cherries):
        v = 10+k
        edges.extend([(8 if k<2 else 9,v,e),(v,i,p),(v,j,p)])
    for i,j,length in edges:
        graph[i].append((j,length)); graph[j].append((i,length))
    assert len(edges) == 13
    assert all(len(graph[i]) == 1 for i in range(8))
    assert all(len(graph[i]) == 3 for i in range(8,14))
    assert all(length > 0 for _,_,length in edges)
    distances = []
    for i,j in combinations(range(8),2):
        stack = [(i, -1, Q(0))]
        while stack:
            vertex, parent, length = stack.pop()
            if vertex == j:
                distances.append(length); break
            stack.extend((v,vertex,length+l) for v,l in graph[vertex] if v != parent)
        else:
            raise AssertionError("Disconnected tree")
    return distances


def main():
    profiles = 0
    first_positive = None
    for n in range(4,17):
        for x in range(1,n):
            for y in range(1,n-x):
                for z in range(1,n-x-y):
                    w = n-x-y-z
                    if w < 1: continue
                    a = set(range(x+y))
                    b = set(range(x)) | set(range(x+y,x+y+z))
                    ra, rb = residual_vector(n,a), residual_vector(n,b)
                    actual = inner(ra,rb)
                    assert actual == gram_formula(x,y,z,w)
                    assert (actual>0) == ((x*w-y*z)**2 > x*w*(x+w-1)+y*z*(y+z-1))
                    if n<=7: assert actual<=0
                    if actual>0 and first_positive is None: first_positive=n
                    profiles += 1
    assert first_positive == 8
    assert gram_formula(1,3,3,1) == Q(6,7)
    for n in range(8,101):
        assert gram_formula(1,3,n-5,1) == Q(12*(n-5)*(n-7),(n-1)*(n-2)) > 0
    checked_metrics = 0
    for e in [Q(1,100),Q(1,16),Q(1,10000),Q(1,32),Q(1,20)]:
        a,b,d,c = metrics(e)
        assert d == tree_graph(e)
        assert c == tree_graph(e,wrong=True)
        universe=frozenset(range(8))
        assert all(compatible(frozenset(s),frozenset(t),universe) for s in a for t in a)
        assert all(compatible(frozenset(s),frozenset(t),universe) for s in b for t in b)
        assert all(s!=t and s!=universe-t for s in a for t in b)
        p,r,star=fit_star(from_vector(8,d))
        assert p==[Q(9+6*e,7)]*8
        wrong=sum((x-y)**2 for x,y in zip(d,c))
        assert star==16*(6*e*e+4*e+3)/7
        assert wrong==(128*e*e+36*e+27)/4
        assert star-wrong==(3+4*e-512*e*e)/28 >= Q(5,112)
        # The square decomposition holds for signed and unequal pendants.
        for trial in range(12):
            pp=[Q((3*i+trial)%13-5,7) for i in range(8)]
            actual=sum((d[k]-pp[i]-pp[j])**2 for k,(i,j) in enumerate(combinations(range(8),2)))
            v=[q-p[0] for q in pp]
            assert actual==star+6*sum(q*q for q in v)+sum(v)**2
        payload={"distances":[list(map(str,row)) for row in from_vector(8,d)],
                 "splits":[sorted(s) for s in b]}
        answer=certificate(payload)
        assert not answer["star_optimal_with_unrestricted_pendants"]
        assert answer["nonnegative_star"]
        assert Q(answer["witness"]["rss_improvement"])>0
        if e==Q(1,100):
            sample=Path(__file__).with_name('example.json')
            if sample.exists(): assert json.loads(sample.read_text())==payload
        checked_metrics += 1
    # A quartet's incompatible edge score is strictly negative.
    d=[Q(2)+q for q in split_vector(4,{0,1})]
    answer=certificate({"distances":[list(map(str,row)) for row in from_vector(4,d)],
                        "splits":[[0,2]]})
    assert answer["star_optimal_with_unrestricted_pendants"]
    print(json.dumps({"status":"passed", "exact_crossing_profiles":profiles,
        "first_positive_order":first_positive, "all_order_family_checks":93,
        "positive_binary_metric_families_checked":checked_metrics,
        "signed_star_square_checks":60, "lean_compilation":"not run"},indent=2))


if __name__ == '__main__':
    main()
