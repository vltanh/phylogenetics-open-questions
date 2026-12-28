"""Exact quartet reconstruction for the Figure 7 family of type-14 networks."""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
import json
from math import prod
from pathlib import Path

from type14 import BOTTOM, SWITCHES, switch_mass, switched_edges


def key(a, b, c, d):
    return frozenset((frozenset((a, b)), frozenset((c, d))))


def quartets(top, bottom, inheritance, survival, *, polynomial=False):
    """Evaluate the mixture by cutting the concrete displayed trees.

    Order the survival values from L1 to R1 along the unrooted spine.
    polynomial=True permits algebraic evaluations outside the open cube.
    """
    top, bottom = tuple(top), tuple(bottom)
    z, w = tuple(map(F, inheritance)), tuple(map(F, survival))
    if len(top) < 2 or len(bottom) != 3 or len(set(top+bottom)) != len(top)+3:
        raise ValueError("Expected distinct top and bottom labels, with at least two on top")
    if len(z) != 3 or len(w) != len(top)+3:
        raise ValueError("Wrong number of inheritance or spine parameters")
    if not polynomial and not all(0 < x < 1 for x in z+w):
        raise ValueError("All parameters must be strictly between zero and one")

    names = tuple(f"a{i}" for i in range(len(top)))
    rename = dict(zip(names+BOTTOM, top+bottom))
    path = ["L1", "L", *["port_"+a for a in names], "R", "R1"]
    weight = {frozenset(e): x for e, x in zip(zip(path, path[1:]), w, strict=True)}
    ans = defaultdict(F)
    for bits in SWITCHES:
        prob = switch_mass(z, bits)
        edges = switched_edges(names, bits)
        neighbors = defaultdict(set)
        for u, v in edges:
            neighbors[u].add(v)
            neighbors[v].add(u)
        cuts = []
        for u, v in edges:
            if frozenset((u, v)) not in weight:
                continue
            component, stack = {u}, [u]
            while stack:
                for i in neighbors[stack.pop()]-{v}-component:
                    component.add(i)
                    stack.append(i)
            cuts.append(({rename[x] for x in component if x in rename}, weight[frozenset((u, v))]))
        for a, b, c, d in combinations(top+bottom, 4):
            taxa = {a, b, c, d}
            resolved, x = set(), F(1)
            for side, y in cuts:
                pair = frozenset(side & taxa)
                if len(pair) == 2:
                    resolved.add(frozenset((pair, frozenset(taxa-pair))))
                    x *= y
            if len(resolved) != 1:
                raise ValueError("The restricted switching must be a resolved tree")
            for s in (key(a,b,c,d), key(a,c,b,d), key(a,d,b,c)):
                ans[s] += prob*(x/3 + (1-x if s in resolved else 0))
    return dict(ans)


def point(q, triple, i):
    a, b, c = triple
    base = q[key(b,i,a,c)]
    return q[key(a,i,b,c)]-base, q[key(c,i,a,b)]-base


def area(q, triple, bottom):
    (a,b), (c,d), (e,f) = (point(q, triple, i) for i in bottom)
    return (c-a)*(f-b)-(e-a)*(d-b)


def candidates(q, labels):
    """Bottom triples passing every top-triple collinearity test."""
    for bottom in combinations(sorted(labels), 3):
        top = sorted(set(labels)-set(bottom))
        if all(area(q, t, bottom) == 0 for t in combinations(top, 3)):
            yield bottom


def ordered_top(q, top, bottom):
    """Recover betweenness from the unique minimum on each top triple."""
    between = {}
    for t in combinations(top, 3):
        medians = set()
        for i in bottom:
            by_taxon = {a: q[key(a,i,*(x for x in t if x != a))] for a in t}
            least = min(by_taxon.values())
            medians.update(a for a in t if by_taxon[a] == least)
        if len(medians) != 1:
            raise ValueError("No unique common middle label")
        between[frozenset(t)] = medians.pop()
    endpoints = sorted(set(top)-set(between.values()))
    if len(endpoints) != 2:
        raise ValueError("The top triples do not determine a path")
    first = endpoints[0]

    def rank(a):
        if a == first:
            return 0
        return 1+sum(between[frozenset((first,x,a))] == x for x in top if x not in (first,a))
    order = tuple(sorted(top, key=rank))
    if any(between[frozenset(t)] != t[1] for t in combinations(order, 3)):
        raise ValueError("Inconsistent betweenness")
    return order


def gap(q, a, b, i, j):
    return q[key(a,b,i,j)] - q[key(a,i,b,j)]


def probe(q, triple, bottom):
    a, b, c = triple
    L, R = zip(*(point(q, triple, i) for i in bottom))
    J = {(i,j): gap(q,a,c,u,v)-gap(q,b,c,u,v)
         for i,u in enumerate(bottom) for j,v in enumerate(bottom) if i != j}
    return L, R, J


def end_label(q, triple, bottom):
    L, _, J = probe(q, triple, bottom)
    score = J[0,1]*L[2] - J[2,1]*L[0]
    return bottom[0 if score < 0 else 2 if score > 0 else 1]


def recover(q, labels, bottom=None):
    """Invert an exact rational quartet law, optionally fixing the bottom set.

    The first top endpoint is chosen in lexicographic order. A reversal
    swaps bottom roles 0 and 2 and complements the corresponding weights.
    """
    labels = tuple(labels)
    if len(labels) < 6 or len(set(labels)) != len(labels):
        raise ValueError("Expected at least six distinct labels")
    if bottom is None:
        choices = list(candidates(q, labels))
        if len(choices) != 1:
            raise ValueError("The area test does not specify a unique bottom triple")
        bottom = choices[0]
    if len(set(bottom)) != 3 or len(bottom) != 3 or not set(bottom) <= set(labels):
        raise ValueError("Expected a bottom triple drawn from the label set")
    top = ordered_top(q, sorted(set(labels)-set(bottom)), bottom)
    t = top[0],top[1],top[-1]
    u = end_label(q, t, bottom)
    v = end_label(q, t[::-1], bottom)
    if u == v:
        raise ValueError("The isolated bottom labels must differ")
    b = u,(set(bottom)-{u,v}).pop(),v
    L, R, J = probe(q,t,b)
    unequal = next(((i,j) for i,j in combinations(range(3),2) if R[i] != R[j]), None)
    if unequal is None:
        H = gap(q,t[0],t[2],b[1],b[2])-gap(q,t[0],t[2],b[0],b[2])
        if H <= 0:
            raise ValueError("Missing shared-parent signal")
        first = (J[1,2]-J[0,2])/H
    else:
        i,j = unequal
        first = (L[i]*R[j]-L[j]*R[i])/(R[j]-R[i])
    if not 0 < first < 1:
        raise ValueError("Invalid survival of the first top interval")
    z = tuple(x/first for x in L)
    if not all(0 < x < 1 for x in z):
        raise ValueError("Invalid recovered inheritance")
    x, y = 1-first, 1-R[0]/(1-z[0])

    def near(triple, prob, tail, a, c):
        L0, _, J0 = probe(q,triple,b)

        def arm(i):
            return (-J0[i,c]/L0[i]-(1-prob[c])*tail)/prob[c]
        X = arm(a)
        if X <= 0:
            raise ValueError("Invalid recovered end interval")
        return X, arm(1)/X
    X, k = near(t,z,y,0,2)
    Y, h = near(t[::-1],tuple(1-r for r in z),x,2,0)
    gaps = [1-point(q,(a,b0,top[-1]),b[0])[0]/z[0] for a,b0 in zip(top,top[1:-1])]
    gaps.append(1-point(q,(top[0],top[-2],top[-1]),b[0])[1]/(1-z[0]))
    survival = (k,X,*gaps,Y,h)
    if quartets(top,b,z,survival) != q:
        raise ValueError("The reconstructed parameters do not reproduce the quartet law")
    return top,b,z,survival


def short_probe(q, top, bottom):
    """Detect tied inheritance and compute the signed one-top contrasts."""
    a,b = top
    d, tie = {}, []
    for i in bottom:
        j,k = sorted(set(bottom)-{i})
        d[i] = q[key(a,i,j,k)]-q[key(b,i,j,k)]
    for i,j in combinations(bottom,2):
        if q[key(a,i,b,j)] == q[key(a,j,b,i)]:
            if d[i] == d[j]:
                raise ValueError("A tied pair must have distinct one-top contrasts")
            tie.append((i,j) if d[i] > d[j] else (j,i))
    return d,tie


def certified_order(q, top, bottom, error=0):
    """Return forced ordered pairs for a known top set and entrywise CF error."""
    a,b = top
    if error < 0 or len(bottom) != 3 or len({a,b,*bottom}) != 5:
        raise ValueError("Expected distinct labels and nonnegative error")
    delta = {}
    for i in bottom:
        j,k = sorted(set(bottom)-{i})
        delta[i] = q[key(a,i,j,k)]-q[key(b,i,j,k)]
    forced = set()
    for i in bottom:
        for j in bottom:
            if i == j:
                continue
            mixed = q[key(a,i,b,j)]-q[key(a,j,b,i)]
            if delta[i]-delta[j] >= max(4*error, mixed+6*error):
                forced.add((i,j))
    if any((j,i) in forced or any((j,k) in forced and (k,i) in forced for k in bottom)
           for i,j in forced):
        raise ValueError("The observed order is inconsistent with the model and error bound")
    return forced


def recover_short(q, top, bottom):
    """Homogeneous inverse for the two specified top labels, in reference order."""
    a,b = top
    d,tie = short_probe(q,top,bottom)
    if len(tie) != 3:
        raise ValueError("The five-label inverse requires homogeneous inheritance")
    i,j,k = sorted(bottom,key=d.get,reverse=True)
    U = gap(q,a,b,j,k)-gap(q,a,b,i,k)
    V = gap(q,a,b,i,j)-gap(q,a,b,i,k)
    if U <= 0 or V <= 0:
        raise ValueError("Expected positive shared-port gaps")
    r,s = (d[i]-d[j])/U,(d[j]-d[k])/V
    z,x = s/(r+s),1-r-s
    near = 1-(q[key(a,i,j,k)]-q[key(a,j,i,k)]-(1-z)*U)/z**3
    far = 1-(q[key(b,k,i,j)]-q[key(b,j,i,k)]-z*V)/(1-z)**3
    if not 0 < near < 1 or not 0 < far < 1:
        raise ValueError("Invalid inferred port survival")
    X,Y = U/(z*z*(1-near)), V/((1-z)**2*(1-far))
    values = (tuple(top),(i,j,k),(z,)*3,(near,X,x,Y,far))
    if quartets(*values) != q:
        raise ValueError("The homogeneous inverse does not match the input")
    return values


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("example", type=Path)
    data = json.loads(parser.parse_args().example.read_text())
    top, bottom = tuple(data["top"]), tuple(data["bottom"])
    law = quartets(top, bottom, data["left_probabilities"], data["survival"])
    a,b,z,s = recover(law, top+bottom)
    print(json.dumps({"top": a, "bottom": b, "left_probabilities": list(map(str,z)),
                      "survival": list(map(str,s))}, indent=2))
