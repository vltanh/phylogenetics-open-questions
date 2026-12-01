"""Reference checks using direct cuts, full pair sweeps and enumerated hierarchies."""
from fractions import Fraction as F
from itertools import combinations,product
from random import Random
from fit import fit,cut_minima,AdjacentMax,RangeMax,yushmanov,fit_bands


def ref(D,s):
    n=len(D)
    p=[(s+1+i)%n for i in range(n)]
    weights=[min(D[x][y] for x in p[:g+1] for y in p[g+1:]) for g in range(n-1)]
    return max(D[p[i]][p[j]]-max(weights[i:j]) for i,j in combinations(range(n),2))*F(1,2)


def brute(D):
    # Every optimum on these integer matrices has half-integral gap heights
    # in [0,max(D)] after clipping, by construction of the centered fit.
    n=len(D)
    m=max(map(max,D))
    ans=m
    for w in product(range(2*m+1),repeat=n-1):
        for s in range(n):
            peak=max(abs(2*D[(s+i)%n][(s+j)%n]-max(w[i:j]))
                     for i,j in combinations(range(n),2))
            ans=min(ans,F(peak,2))
    return ans


def sl(D):
    u=[r[:] for r in D]
    for k in range(len(D)):
        for i in range(len(D)):
            for j in range(len(D)):
                u[i][j]=min(u[i][j],max(u[i][k],u[k][j]))
    return u


def structure(M):
    return {frozenset(j for j,x in enumerate(row) if x<=h)
            for row in M for h in row}


def check():
    rng=Random(19976)
    rects=seams=full=micro=exhaustive=0
    witness=None
    for size in (2,10,40,270,4200):
        v=[rng.randrange(11) for _ in range(size)]
        idx=RangeMax(v)
        for _ in range(400):
            i,j=sorted(rng.choices(range(size),k=2))
            assert idx.get(i,j)==max(v[i:j+1])
            micro+=1
    for n in range(2,12):
        for rep in range(13):
            D=[[0]*n for _ in range(n)]
            for i,j in combinations(range(n),2):
                D[i][j]=D[j][i]=rng.randrange(1,10)
            q=AdjacentMax(D)
            for a,g,b in combinations(range(2*n+1),3):
                assert q.get(a,g-1,b-1)==max(D[i%n][j%n] for i in range(a,g) for j in range(g,b))
                rects+=1
            best,s,U,scores=fit(D)
            assert scores==[ref(D,t) for t in range(n)]
            assert best==ref(D,s)==min(scores)
            assert max(abs(D[i][j]-U[i][j]) for i,j in combinations(range(n),2))==best
            assert all(U[i][k]<=max(U[i][j],U[j][k]) for i in range(n) for j in range(n) for k in range(n))
            for C in structure(U):
                assert sum((i in C) != ((i+1)%n in C) for i in range(n))<=2
            for rad in (best,max(F(0),best-F(1,2))):
                lo=[[max(0,x-rad) for x in row] for row in D]
                hi=[[x+rad if i!=j else 0 for j,x in enumerate(row)] for i,row in enumerate(D)]
                cuts,W=fit_bands(lo,hi)
                assert cuts==[t for t,v in enumerate(scores) if v<=rad]
                if cuts:
                    assert all(lo[i][j]<=W[i][j]<=hi[i][j] for i in range(n) for j in range(n))
            seams+=n
            full+=1
            if witness is None and n>=4:
                o=yushmanov(D,0,n-1)
                _,_,Y,_=fit(D,o)
                if structure(Y)!=structure(sl(D)):
                    witness=(D,o,Y,sl(D))
    for vals in product(range(2),repeat=6):
        D=[[0]*4 for _ in range(4)]
        for (i,j),x in zip(combinations(range(4),2),vals):
            D[i][j]=D[j][i]=x
        assert fit(D)[0]==brute(D)
        exhaustive+=1
    assert witness is not None
    print(f"{micro} one-dimensional queries, {rects} adjacent rectangles, {seams} seams of {full} circles, {exhaustive} exhaustive fits.")
    print("Distinct single-linkage hierarchy witness:",witness)

if __name__=='__main__':
    check()

# Metric witness for the family supplied by Algorithm 1.
D = [[0,6,5,10],[6,0,6,9],[5,6,0,6],[10,9,6,0]]
o = yushmanov(D,0,3)
assert o == [0,1,2,3]
assert frozenset({0,2}) in structure(sl(D))
assert fit(D,o)[3] == [F(5,2),F(5,2),F(2),F(2)]
assert frozenset({0,2}) not in structure(fit(D,o)[2])
