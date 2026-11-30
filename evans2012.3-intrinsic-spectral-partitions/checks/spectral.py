#!/usr/bin/env python3
"""Exact rational spectral-partition certificates (Python standard library).

An eigensystem is an INPUT certificate, not numerically guessed by this tool.
It is checked against the actual tree/read covariance before use. The full
positive spectrum is certified by reconstruction. Rational certificates suffice
for all examples in this package; irrational spectra require an algebraic or
interval backend, which this prototype does not claim to provide.
"""
from fractions import Fraction as F
from itertools import product


def dot(x, y):
    return sum((a*b for a,b in zip(x,y)), F(0))


def gram(rows):
    return [[dot(a,b) for b in rows] for a in rows]


def matmul(a,b):
    bt=list(zip(*b))
    return [[dot(row,col) for col in bt] for row in a]


def transpose(a):
    return list(map(list,zip(*a)))


def sign(x):
    return (x>0)-(x<0)


def sign_partition(rows):
    groups={}
    for i,row in enumerate(rows):
        p=F(1)
        for x in row: p*=x
        groups.setdefault(sign(p),[]).append(i)
    return sorted(groups.values())


def intrinsic_partition(rows):
    """Exact zero-distance equivalence classes; O(E^2 k) arithmetic."""
    p=gram(rows)
    groups=[]
    for i in range(len(rows)):
        for group in groups:
            j=group[0]
            if p[i][i]+p[j][j]-2*p[i][j]==0:
                group.append(i)
                break
        else: groups.append([i])
    return groups


def pair_certificate(x,y):
    """Sharp rank-two generic-rotation test, with explicit failure witnesses."""
    x=list(map(F,x)); y=list(map(F,y))
    if len(x)!=2 or len(y)!=2 or dot(x,x)==0 or dot(y,y)==0:
        raise ValueError('two nonzero two-dimensional rows required')
    cross=x[0]*y[1]-x[1]*y[0]
    d=dot(x,y)
    r=d*cross
    if r==0:
        return {'stable':True, 'relation':'same' if cross==0 else 'different'}
    q=cross*cross-d*d
    den=4*(1+r*r+q*q)
    frames=[]
    for t in [-r/den,r/den]:
        c=x[0]-t*x[1]; s=x[1]+t*x[0]
        def rotated_product(z): return (c*z[0]+s*z[1])*(-s*z[0]+c*z[1])
        a,b=rotated_product(x),rotated_product(y)
        assert c*c+s*s>0 and a!=0 and b!=0
        frames.append({'c':c,'s':s,'products':(a,b),'same':sign(a)==sign(b)})
    assert frames[0]['same'] and not frames[1]['same']
    return {'stable':False,'frames':frames}


def rank_two_partition_certificate(rows):
    if not rows: return {'stable':True}
    for i in range(len(rows)):
        cert=pair_certificate(rows[0],rows[i])
        if not cert['stable']: return {'stable':False,'pair':(0,i),**cert}
    return {'stable':True}


def tree_covariance(edges, reads, m, n):
    """Rooted finite tree, positive rational lengths, vertex-atom read measures.

    Edges are (parent, child, length). Reads are dictionaries vertex->probability.
    Interior atoms are represented by subdividing their edge. Root/leaf vertices
    have zero length measure; each open edge has a constant descendant mass.
    Returns (edge lengths, covariance kernel array).
    """
    if m<=0 or n<=0 or len(reads)!=m+n: raise ValueError('sample sizes')
    children={}; parent={}; vertices=set()
    for a,b,length in edges:
        if a==b or b in parent or F(length)<=0: raise ValueError('invalid tree edge')
        parent[b]=a; children.setdefault(a,[]).append(b); vertices|={a,b}
    roots=vertices-set(parent)
    if len(roots)!=1: raise ValueError('one root required')
    root=next(iter(roots)); order=[]; stack=[root]; seen=set()
    while stack:
        a=stack.pop()
        if a in seen: raise ValueError('cycle')
        seen.add(a); order.append(a); stack.extend(children.get(a,[]))
    if seen!=vertices: raise ValueError('disconnected tree')
    descendants=[]
    for read in reads:
        if set(read)-vertices or any(F(p)<0 for p in read.values()):
            raise ValueError('invalid probability measure')
        if sum(map(F,read.values()),F(0))!=1: raise ValueError('read total must be one')
        mass={v:F(read.get(v,0)) for v in vertices}
        for v in reversed(order):
            if v in parent: mass[parent[v]]+=mass[v]
        descendants.append([mass[b] for a,b,l in edges])
    means=[sum(col,F(0))/len(reads) for col in zip(*descendants)]
    centered=[[row[j]-means[j] for j in range(len(edges))] for row in descendants]
    kernel=[[sum((row[e]*row[f] for row in centered),F(0))/(m*n)
             for f in range(len(edges))] for e in range(len(edges))]
    return [F(l) for a,b,l in edges],kernel


def check_positive_spectrum(lengths,kernel,basis,eigenvalues):
    """Certify all positive eigenmodes by orthonormality and reconstruction."""
    e=len(lengths); r=len(eigenvalues)
    if any(l<=0 for l in lengths) or any(l<=0 for l in eigenvalues):
        raise ValueError('positive edge lengths and retained eigenvalues required')
    if len(basis)!=e or any(len(row)!=r for row in basis): raise ValueError('shape')
    for j,k in product(range(r),repeat=2):
        if sum((lengths[i]*basis[i][j]*basis[i][k] for i in range(e)),F(0))!=(j==k):
            raise ValueError('not orthonormal in tree length measure')
    for i,j in product(range(e),repeat=2):
        if sum((eigenvalues[k]*basis[i][k]*basis[j][k] for k in range(r)),F(0))!=kernel[i][j]:
            raise ValueError('spectral reconstruction does not match source covariance')
    return True


def select_complete_blocks(basis,eigenvalues,k):
    """Select the k largest positive modes; reject a cutoff through a tie."""
    if not 1<=k<=len(eigenvalues): raise ValueError('invalid retained rank')
    order=sorted(range(len(eigenvalues)),key=lambda i:eigenvalues[i],reverse=True)
    if k<len(order) and eigenvalues[order[k-1]]==eigenvalues[order[k]]:
        raise ValueError('cutoff splits a repeated eigenvalue')
    return [[row[j] for j in order[:k]] for row in basis]


V=[[F(1,2),F(1,2),F(1,2)], [F(1,2),-F(1,2),-F(1,2)],
   [-F(1,2),F(1,2),-F(1,2)],[-F(1,2),-F(1,2),F(1,2)]]
W=[[-F(1,10),F(1,50),F(43,50)],[F(7,10),F(23,50),-F(11,50)],
   [-F(7,10),F(17,50),-F(19,50)],[F(1,10),-F(41,50),-F(13,50)]]


def star_reads(basis,t):
    return [{j:F(1,4)+F(1,8)*sum((basis[i][k]*(1+k*t)*basis[j][k]
                                   for k in range(3)),F(0))
             for j in range(4)} for i in range(4)]
