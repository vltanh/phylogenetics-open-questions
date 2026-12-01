#!/usr/bin/env python3
"""Exact five-component F inversion. Requires SymPy; input entries are rational JSON strings."""
from itertools import combinations, permutations
import json
import sys
import sympy as sp

PAIRS = [(0,2),(0,3),(1,3),(1,4),(2,4)]
ORDERS = [(0,)+p for p in permutations(range(1,5)) if p[0]<p[-1]]

def quartet_matrix(g,x,y,z):
    """Independent displayed-tree construction, aggregating all five quartets."""
    F = sp.zeros(5)
    for prob,pos in ((g,[1,1,2,3,4]),(1-g,[4,1,2,3,4])):
        for quartet in combinations(range(5),4):
            order=sorted(quartet,key=lambda i:(pos[i],i))
            t=sp.prod([x,y,z][pos[order[1]]-1:pos[order[2]]-1])
            major={frozenset(order[:2]),frozenset(order[2:])}
            for i,j in combinations(quartet,2):
                v=prob*((1-2*t/3) if frozenset((i,j)) in major else t/3)
                F[i,j]+=v
                F[j,i]+=v
    return F.applyfunc(sp.factor)

def contrasts(F):
    return [sp.factor(F[i,(j+1)%5]+F[(i+1)%5,j]-F[i,j]-F[(i+1)%5,(j+1)%5])
            for i,j in PAIRS]

def chart(A,B,C,D,E=0):
    vals=[-A-B+3*C+D+E+6,-A-B-C+D-E+6,A-B-C-D-E+6,A+3*B-C-D+E+6,
          3*A+B-C+D-E+6,-A+B-C-D-E+6,-A-B-C-D+E+6,-A+B+C-D+3*E+6,
          -A-B+C-D-E+6,A-B+C+3*D-E+6]
    F=sp.zeros(5)
    for (i,j),v in zip(combinations(range(5),2),vals):F[i,j]=F[j,i]=v/6
    return F

def positive(v):
    ans=sp.simplify(v).is_positive
    if ans is None: raise ValueError('Could not certify algebraic sign')
    return ans

def ordered_inverse(F):
    """Order 0,1,2,3,4 with hybrid 0; exact image test and radical inverse."""
    A,B,E,C,D=contrasts(F)
    if E!=0 or not all(positive(v) for v in (A,B,C,D)): return None
    S,T=A+D,B+C
    if not positive(12-3*S-T):return None
    y=(sp.sqrt((8+S-T)**2-16*(3*S+T-12))-(8+S-T))/8
    if not positive(D*(y+3)-3*C*(1-y)) or not positive(A*(y+3)-3*B*(1-y)):return None
    g=(D/(1-y)+C/(y+3))/4
    x=1-C/(g*(y+3))
    z=1-B/((1-g)*(y+3))
    return tuple(sp.radsimp(sp.simplify(v)) for v in (g,x,y,z))

def recover(F):
    """Return every exact representative (at most one) or reject the positive model."""
    F=sp.Matrix(F)
    if F.shape!=(5,5) or F!=F.T or any(F[i,i]!=0 for i in range(5)):
        raise ValueError('Expected a symmetric 5 by 5 matrix with diagonal zero')
    if any(sum(F.row(i))!=4 for i in range(5)):
        raise ValueError('Each population row must sum to four')
    out=[]
    for order in ORDERS:
        P=F.extract(order,order)
        ds=contrasts(P)
        if any(positive(-v) for v in ds):continue
        zeros=[k for k,v in enumerate(ds) if v==0]
        if len(zeros)!=1:continue
        hybrid=[4,2,0,3,1][zeros[0]]
        oriented=order[hybrid:]+order[:hybrid]
        Q=F.extract(oriented,oriented)
        par=ordered_inverse(Q)
        if par is not None:
            assert all(sp.simplify(v)==0 for v in (quartet_matrix(*par)-Q))
            out.append({'order':list(oriented),'hybrid':oriented[0],
                        'g_x_y_z':[str(v) for v in par],
                        'decimal':[str(sp.N(v,20)) for v in par]})
    return out

def main():
    data=json.load(open(sys.argv[1])) if len(sys.argv)>1 else json.load(sys.stdin)
    F=[[sp.Rational(str(v)) for v in row] for row in data['F']]
    found=recover(F)
    print(json.dumps({'status':'exact_positive_five_cycle' if found else 'outside_positive_five_cycle_image',
                      'solutions':found,'arithmetic':'exact rational and quadratic algebraic'},indent=2))

if __name__=='__main__':main()
