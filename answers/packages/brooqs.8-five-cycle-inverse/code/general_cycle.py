#!/usr/bin/env python3
"""BROOQS inversion from a rational score matrix in arbitrary component order."""
from __future__ import annotations
from itertools import combinations
from math import comb, isqrt
from fractions import Fraction as Q
import json, sys

def prod(xs):
    z=Q(1)
    for x in xs: z*=x
    return z

def forward(g,e):
    d=len(e)+2
    F=[[Q(0) for _ in range(d)] for _ in range(d)]
    products = {}
    for i in range(len(e)+1):
        products[i,i] = Q(1)
        for j in range(i,len(e)):
            products[i,j+1] = products[i,j]*e[j]
    for weight,pos in ((g,[1]+list(range(1,d))),
                       (1-g,[d-1]+list(range(1,d)))):
        for quartet in combinations(range(d),4):
            ordered=sorted(quartet,key=lambda i:(pos[i],i))
            middle=products[pos[ordered[1]]-1,pos[ordered[2]]-1]
            major={frozenset(ordered[:2]),frozenset(ordered[2:])}
            for i,j in combinations(quartet,2):
                value=weight*((1-2*middle/3) if frozenset((i,j)) in major
                              else middle/3)
                F[i][j]+=value
                F[j][i]+=value
    return F

def delta(F,i,j):
    d=len(F)
    return F[i][(j+1)%d]+F[(i+1)%d][j]-F[i][j]-F[(i+1)%d][(j+1)%d]

def positive(v):
    if isinstance(v,Q):return v>0
    import sympy as sp
    v=sp.simplify(v)
    if v.is_positive is None:
        raise ValueError("Could not certify algebraic sign of "+str(v))
    return bool(v.is_positive)

def equal(a,b):
    if a==b:return True
    import sympy as sp
    return sp.simplify(a-b)==0

def sqroot(v):
    if isinstance(v,Q):
        if v<0:return None
        a,b=isqrt(v.numerator),isqrt(v.denominator)
        if a*a==v.numerator and b*b==v.denominator:return Q(a,b)
        import sympy as sp
        return sp.sqrt(sp.Rational(v.numerator,v.denominator))
    import sympy as sp
    if not (v.is_nonnegative):return None
    return sp.sqrt(v)

def middle_sums(e):
    d=len(e)+2
    SL=sum(((d-k-1)*prod(e[r-1] for r in range(2,k))
             for k in range(2,d-1)),Q(0))
    SR=sum((prod(e[r-1] for r in range(k,min(l,d-2)))
             for k in range(2,d-1) for l in range(k+1,d)),Q(0))
    SE=sum((prod(e[r-1] for r in range(k,d-2))
             for k in range(2,d-1)),Q(0))
    return SL,SR,SE

def inverse(F):
    """Return unique exact positive parameters or None."""
    d=len(F)
    if d<7:raise ValueError("Use companion FiveCycle/SixCycle inverse for d=5,6")
    if any(len(row)!=d for row in F):return None
    if any(F[i][i]!=0 or any(not equal(F[i][j],F[j][i]) for j in range(d))
           for i in range(d)):return None
    if any(not equal(sum(row),comb(d-1,3)) for row in F):return None
    L={j:delta(F,1,j) for j in range(3,d-2)}
    R={i:delta(F,i,d-2) for i in range(2,d-3)}
    if any(not positive(z) for z in [*L.values(),*R.values()]):return None
    e=[Q(0) for _ in range(d-2)]
    if d==7:
        M=delta(F,2,4)
        if not positive(M):return None
        p=2*L[4]/L[3]
        q=2*R[2]/R[3]
        K=3*M/(2*p*q)
        disc=sqroot(K*K+4*K)
        if disc is None:return None
        e[2]=(2+K-disc)/2
        if not positive(e[2]) or not positive(1-e[2]):return None
        e[1]=1-q*(1-e[2])/e[2]
        e[3]=1-p*(1-e[2])/e[2]
    else:
        p=Q(d-5,d-6)*L[4]/L[3]
        q=Q(3,2)*R[3]/R[4]
        e[2]=p*(1+q)/(1+p)
        e[3]=q*(1+p)/(1+q)
        e[1]=1-2*(R[2]/R[3])*(1-e[2])/e[2]
        for j in range(4,d-3):
            e[j]=1-Q(d-j-2,d-j-3)*(L[j+1]/L[j])*(1-e[j-1])/e[j-1]
    if any(not positive(z) or not positive(1-z) for z in e[1:-1]):
        return None
    a=3*L[3]/((d-5)*e[1]*(1-e[2]))
    b=3*R[d-4]/((d-5)*e[d-4]*(1-e[d-5]))
    SL,SR,SE=middle_sums(e)
    C=Q(comb(d-2,2))-Q(2,3)*SL-Q(1,3)*SR
    if not positive(C):return None
    g=(F[0][1]-SR/3-Q(2,3)*a*SL+Q(1,3)*b*SE)/C
    if not positive(g) or not positive(1-g):return None
    e[0]=1-a/g
    e[-1]=1-b/(1-g)
    if any(not positive(z) or not positive(1-z) for z in e):return None
    reconstructed=forward(g,e)
    if any(not equal(F[i][j],reconstructed[i][j])
           for i in range(d) for j in range(d)):return None
    return (g,e)


def cyclic_order(F):
    """Recover an orientation from a symmetric BROOQS matrix, or return None."""
    d = len(F)
    if d < 5 or any(len(row) != d for row in F):
        return None
    if any(F[i][j] != F[j][i] for i, j in combinations(range(d), 2)):
        return None
    scores = [[None]*d for _ in range(d)]
    for a, b, c, t in combinations(range(d), 4):
        matchings = ((a,b,c,t), (a,c,b,t), (a,t,b,c))
        sums = [F[i][j]+F[k][l] for i,j,k,l in matchings]
        for r, (i,j,k,l) in enumerate(matchings):
            value = min(sums[(r+1)%3], sums[(r+2)%3]) - sums[r]
            for u, v in ((i,j), (k,l)):
                if scores[u][v] is None or scores[u][v] < value:
                    scores[u][v] = scores[v][u] = value
    neighbors = []
    for i in range(d):
        order = sorted((j for j in range(d) if j != i), key=scores[i].__getitem__)
        if scores[i][order[1]] == scores[i][order[2]]:
            return None
        neighbors.append(set(order[:2]))
    if any(i not in neighbors[j] for i in range(d) for j in neighbors[i]):
        return None
    pairs = sorted((F[i][j], i, j) for i, j in combinations(range(d), 2))
    if pairs[0][0] == pairs[1][0]:
        return None
    _, i, j = pairs[0]
    common = neighbors[i] & neighbors[j]
    if len(common) != 1:
        return None
    h, = common
    order = [h, i]
    while len(order) < d:
        nxt, = neighbors[order[-1]] - {order[-2]}
        if nxt in order:
            return None
        order.append(nxt)
    if order[-1] != j or h not in neighbors[j]:
        return None
    return order


def recover_unordered(F):
    """Exact population inverse with the smaller parent index first."""
    from pathlib import Path
    order = cyclic_order(F)
    if order is None:
        return None
    d = len(order)
    if any(F[i][i] != 0 or sum(F[i]) != comb(d-1, 3) for i in range(d)):
        return None
    rows = [[F[i][j] for j in order] for i in order]
    if d >= 7:
        result = inverse(rows)
        if result is None:
            return None
        g, e = result
    else:
        import sympy as sp
        matrix = sp.Matrix(rows)
        if d == 6:
            from six_cycle import recover
            candidates = recover(matrix)
            if len(candidates) != 1:
                return None
            g, *e = candidates[0]
        else:
            from importlib.util import spec_from_file_location, module_from_spec
            spec = spec_from_file_location("five_cycle", Path(__file__).resolve().parents[1] /
                                           "checks" / "five_cycle.py")
            five = module_from_spec(spec)
            spec.loader.exec_module(five)
            candidate = five.ordered_inverse(matrix)
            if candidate is None:
                return None
            g, *e = candidate
            if any(sp.simplify(v) != 0 for v in five.quartet_matrix(g,*e)-matrix):
                return None
    return order, g, e


def main():
    data = json.load(open(sys.argv[1])) if len(sys.argv) > 1 else json.load(sys.stdin)
    if "F" in data:
        matrix = [[Q(str(v)) for v in row] for row in data["F"]]
    else:
        g, *edges = [Q(str(v)) for v in data["parameters"]]
        matrix = forward(g, edges)
    if len(matrix) < 5:
        raise ValueError("At least five components are required for unique recovery")
    answer = recover_unordered(matrix)
    if answer is None:
        print(json.dumps({"status": "outside_exact_positive_image"}))
    else:
        order, g, edges = answer
        print(json.dumps({"status": "exact_positive_cycle", "order": order,
                          "hybrid": order[0], "parameters": list(map(str, [g, *edges]))},
                         indent=2))


if __name__ == "__main__":
    main()
