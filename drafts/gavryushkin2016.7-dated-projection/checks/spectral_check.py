"""Independent rational-projector helpers adapted from repository PR307.

Feature construction uses exact incidence bases and Gaussian elimination,
not the projection algorithm or its claimed distance formula.
"""
from fractions import Fraction as Q
from itertools import combinations
from trees import Node, normalize, leaves

def topologies(xs):
    xs = tuple(xs)
    if len(xs) == 1:
        return [xs[0]]
    out = []
    for k in range(len(xs)-1):
        for rest in combinations(xs[1:], k):
            a = (xs[0],) + rest
            b = tuple(v for v in xs if v not in a)
            for ta in topologies(a):
                for tb in topologies(b):
                    out.append((ta, tb))
    return out

def dated(shape, scale=1, offset=0):
    count = [0]
    def rec(t):
        if isinstance(t, int):
            return t
        cs = tuple(rec(c) for c in t)
        count[0] += 1
        return Node(Q(scale*count[0]+offset), cs)
    return rec(shape)

def matmul(a,b):
    if not a:
        return []
    return [[sum((a[i][k]*b[k][j] for k in range(len(b))),Q(0))
             for j in range(len(b[0]))] for i in range(len(a))]

def transpose(a):
    return list(map(list,zip(*a)))

def inverse(a):
    n=len(a)
    z=[[Q(a[i][j]) for j in range(n)]+[Q(i==j) for j in range(n)]
       for i in range(n)]
    for k in range(n):
        p=next(i for i in range(k,n) if z[i][k])
        z[k],z[p]=z[p],z[k]
        x=z[k][k]
        z[k]=[v/x for v in z[k]]
        for i in range(n):
            if i!=k:
                x=z[i][k]
                z[i]=[a-x*b for a,b in zip(z[i],z[k])]
    return [r[n:] for r in z]

def feature(t,edges):
    """Construct the spectral feature without using apartment edge times."""
    t=normalize(t)
    vs=sorted(leaves(t)); n=len(vs); d=n-1
    index={v:i for i,v in enumerate(vs)}
    def diff(u,v):
        return [Q(int(index[u]==i)-int(index[v]==i)) for i in range(d)]
    basis=transpose([diff(u,v) for u,v in edges])
    binv=inverse(basis)
    events={}
    def visit(x):
        if isinstance(x,int):return
        events.setdefault(x.time,[]).append(leaves(x))
        for c in x.children:visit(c)
    visit(t)
    parts=[{v} for v in vs]
    prev=[[Q(0) for _ in range(d)] for _ in range(d)]
    f=[[Q(0) for _ in range(d)] for _ in range(d)]
    for time in sorted(events):
        for c in events[time]:
            touch=[s for s in parts if s & c]
            parts=[s for s in parts if not s & c]+[set().union(*touch)]
        cols=[]
        for c in parts:
            root=min(c)
            cols.extend([r[0] for r in matmul(binv,[[x] for x in diff(v,root)])]
                        for v in sorted(c) if v!=root)
        if cols:
            q=transpose(cols)
            proj=matmul(matmul(q,inverse(matmul(transpose(q),q))),transpose(q))
        else:
            proj=[[Q(0) for _ in range(d)] for _ in range(d)]
        f=[[f[i][j]+time*(proj[i][j]-prev[i][j]) for j in range(d)]
           for i in range(d)]
        prev=proj
    return f

def frob_sq_difference(a,b):
    return sum(((x-y)**2 for ra,rb in zip(a,b) for x,y in zip(ra,rb)),Q(0))
