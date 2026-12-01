"""Exact rational checks; independent of the Lean development."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random

def trees(n):
    ts = [((0,-1),(1,-1),(2,-1))]
    for k in range(3,n):
        nxt=[]
        v=-(k-1)
        for t in ts:
            for e in t:
                a,b=e
                nxt.append(tuple(x for x in t if x!=e)+((a,v),(b,v),(k,v)))
        ts=nxt
    return ts

def design(t,n):
    pairs=list(combinations(range(n),2))
    cols=[]
    for e in t:
        a,b=e
        adj={}
        for u,v in t:
            if (u,v)!=e:
                adj.setdefault(u,[]).append(v)
                adj.setdefault(v,[]).append(u)
        stack=[a]; seen={a}
        while stack:
            for v in adj.get(stack.pop(),[]):
                if v not in seen:
                    seen.add(v); stack.append(v)
        cols.append(tuple(int((i in seen)!=(j in seen)) for i,j in pairs))
    return cols

def solve(m,b):
    a=[[Q(x) for x in row]+[Q(y)] for row,y in zip(m,b)]
    for i in range(len(a)):
        j=next(j for j in range(i,len(a)) if a[j][i])
        a[i],a[j]=a[j],a[i]
        v=a[i][i]; a[i]=[x/v for x in a[i]]
        for j in range(len(a)):
            if j!=i:
                v=a[j][i]; a[j]=[x-v*y for x,y in zip(a[j],a[i])]
    return [row[-1] for row in a]

def dot(a,b): return sum(x*y for x,y in zip(a,b))

def fit(cols,d,active):
    cc=[cols[i] for i in active]
    z=solve([[dot(x,y) for y in cc] for x in cc],[dot(x,d) for x in cc])
    w=[Q(0)]*len(cols)
    for i,x in zip(active,z): w[i]=x
    loss=sum((sum(w[i]*cols[i][p] for i in range(len(w)))-d[p])**2
             for p in range(len(d)))
    return w,loss

def compare(n,d):
    relaxed=[]; rejected=[]
    for t in trees(n):
        cols=design(t,n)
        internal=[i for i,(a,b) in enumerate(t) if a<0 and b<0]
        pendant=[i for i in range(len(t)) if i not in internal]
        w,L=fit(cols,d,list(range(len(t))))
        if min(w)>=0: rejected.append(L)
        for k in range(len(internal)+1):
            for active in combinations(internal,k):
                w,L=fit(cols,d,pendant+list(active))
                if all(w[i]>=0 for i in internal): relaxed.append(L)
    assert rejected and min(relaxed)==min(rejected)
    return min(rejected)

def main():
    rng=Random(1967)
    count=0
    for n in (3,4,5,6):
        for _ in range(12 if n<6 else 2):
            D=[[0]*n for i in range(n)]
            for i,j in combinations(range(n),2):
                D[i][j]=D[j][i]=rng.randrange(1,20)
            for k in range(n):
                for i in range(n):
                    for j in range(n):
                        D[i][j]=min(D[i][j],D[i][k]+D[k][j])
            compare(n,[Q(D[i][j]) for i,j in combinations(range(n),2)])
            count+=1
        d=[Q(1 if i==0 else 3) for i,j in combinations(range(n),2)]
        for t in trees(n):
            w,_=fit(design(t,n),d,list(range(len(t))))
            p=next(i for i,e in enumerate(t) if 0 in e)
            assert w[p]==Q(-1,2)
    d=[Q(3,2) if (i,j) in [(0,1),(2,3)] else Q(1)
       for i,j in combinations(range(4),2)]
    assert compare(4,d)>0
    assert min(fit(design(t,4),d,list(range(len(t))))[1] for t in trees(4))==0
    print(f"Exact checks passed: {count} metric instances, nonmetric family n=3..6, and signed quartet gap.")

if __name__=="__main__": main()
