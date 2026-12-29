"""Exact switch-pair search for a specified oriented logDet anomaly.

An integer age j represents j times log(2). The returned rates use decay
and ancestral coalescence rate one. Inheritance values refer to the second
parent in ascending lexical order. Input names are distinct strings.
"""

from fractions import Fraction as F
from itertools import product
from math import prod
import json
import sys


def graph(data):
    arcs = [tuple(e) for e in data["edges"]]
    age = data["ages"]
    if (not arcs or set(age) != {v for e in arcs for v in e}
            or len(set(arcs)) != len(arcs)
            or any(type(t) != int or t < 0 for t in age.values())
            or any(age[u] <= age[v] for u, v in arcs)):
        raise ValueError("expected a distinct arc list and strictly decreasing integer ages")
    parents = {v: sorted(u for u, w in arcs if w == v) for v in age}
    degrees = {v: (len(parents[v]), sum(u == v for u, _ in arcs)) for v in age}
    roots = [v for v in age if not parents[v]]
    if (len(roots) != 1 or any(pair not in {(0,2), (1,2), (2,1), (1,0)}
                                for pair in degrees.values())):
        raise ValueError("expected a rooted binary network")
    leaves = {v for v in age if degrees[v] == (1,0)}
    if any(age[v] for v in leaves):
        raise ValueError("leaves must have age zero")
    hybrids = sorted(v for v in age if degrees[v] == (2,1))
    choices = data.get("common", {})
    alpha = {v: F(str(choices.get(v, 0))) for v in hybrids}
    if set(choices)-set(hybrids) or any(not 0 <= a <= 1 for a in alpha.values()):
        raise ValueError("invalid common-inheritance probability")
    a, b, c = data["triple"]
    if len({a,b,c}) != 3 or not {a,b,c} <= leaves:
        raise ValueError("invalid oriented triple")
    return age, parents, hybrids, alpha


def routes(data):
    age, parents, hybrids, alpha = graph(data)
    leaves = {v for v in age if age[v] == 0}
    paths = {}
    for bits in product((0,1), repeat=len(hybrids)):
        setting = dict(zip(hybrids,bits))
        table = {}
        for leaf in leaves:
            v = leaf
            path = []
            while parents[v]:
                u = parents[v][setting.get(v,0)]
                path.append((u,v))
                v = u
            table[leaf] = path
        paths[bits] = table
    return hybrids, alpha, paths


def compatible(s, t, alpha):
    return all(x == y or a < 1 for x, y, a in zip(s, t, alpha.values()))


def weight(s, t, p, alpha):
    def factor(h, x, y):
        u = p[h] if x else 1-p[h]
        v = p[h] if y else 1-p[h]
        return (1-alpha[h])*u*v + (alpha[h]*u if x == y else 0)
    return prod((factor(h,x,y) for h,x,y in zip(alpha,s,t)),start=F(1))


def search(data):
    """Decide existence by simultaneous walks. No switching enumeration."""
    age, parents, _, alpha = graph(data)
    a, b, c = data["triple"]
    rank = {v:i for i,v in enumerate(sorted(age, key=lambda u:(-age[u], u)))}

    def find(start, common):
        stack, seen = [start], {start}
        while stack:
            x, y, z = stack.pop()
            v = max((x,y,z), key=rank.get)
            for left, right in product(parents[v], repeat=2):
                if (common or alpha.get(v) == 1) and left != right:
                    continue
                if x == z == v and y != v and left == right:
                    return True
                w = (left if x == v else x, right if y == v else y,
                     right if z == v else z)
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        return False

    if not find((a,c,b), True) or find((a,b,c), True):
        return "outside the displayed-triple premise"
    return "admitted" if find((a,b,c), False) else "excluded"


def check(data):
    hybrids, alpha, paths = routes(data)
    a, b, c = data["triple"]

    def displayed(x,y,z):
        return any((set(t[x]) & set(t[y])) - set(t[z]) for t in paths.values())

    if not displayed(a,b,c) or displayed(a,c,b):
        return {"status": "outside the displayed-triple premise"}
    for s, U in paths.items():
        for t, V in paths.items():
            if not compatible(s,t,alpha):
                continue
            edges = sorted(set(U[a]) & (set(V[c])-set(V[b])))
            if edges:
                return certify(data, hybrids, alpha, paths, s, t, edges[0])
    return {"status": "excluded"}


def certify(data, hybrids, alpha, paths, s, t, edge):
    a, b, c = data["triple"]
    T = paths[t]
    D = {v for u,v in T[c][:T[c].index(edge)+1] if v in hybrids}
    adjusted = tuple(y if h in D else x for h,x,y in zip(hybrids,s,t))
    assert compatible(adjusted,t,alpha) and edge in paths[adjusted][a]
    mass = prod(((1-z) if z < 1 else F(1) for z in alpha.values()),
                start=F(1,4**len(hybrids)))
    eta = mass / (2*(len(hybrids)+1))
    p = {h: ((1-eta if y else eta) if h in D else F(1,2)) for h,y in zip(hybrids,t)}
    assert weight(adjusted,t,p,alpha) >= mass
    diff = F(0)
    for x,U in paths.items():
        if edge in U[a]:
            for y,V in paths.items():
                diff += weight(x,y,p,alpha)*((edge in V[c])-(edge in V[b]))
    assert diff >= mass/2
    age = data["ages"]
    R = max(age.values())
    start, end = age[edge[1]], age[edge[0]]
    O = F(1,2**(R+1))
    survival = F(1,2**(end-start))
    gain = F(1,2**(start+1))*(1-survival**2) + survival*O - O
    low = gain*diff/(2*R)
    assert gain > 0 and low > 0
    return {"status": "admitted", "edge": edge, "hybrids": hybrids,
            "first": adjusted, "second": t, "inheritance": p,
            "sharing_gap": diff, "transform_gap_lower_bound": gain*diff/2,
            "edge_rate": 1, "remaining_rate": low, "root_rate": 1, "decay": 1}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    data = json.load(sys.stdin)
    if sys.argv[1:] == ["--search"]:
        print(search(data))
    elif len(sys.argv) == 1:
        print(json.dumps(check(data), default=str, indent=2))
    else:
        raise SystemExit("usage: structure.py [--search] < network.json")
