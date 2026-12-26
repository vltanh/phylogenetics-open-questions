"""Exhaustive subsequence-path verification of the Corpet four-row witness.

This checker never uses the S/M dynamic program or the search implementation.
It enumerates all admissible increasing matched-cell paths and all clustering
comparisons with exact rational arithmetic.
"""
from fractions import Fraction
from itertools import combinations
import json

WORDS = ['BCAAC', 'ABCCC', 'ABABC', 'CABABAC']
PARAM = (16, 15, 1, 29, 9, 19, 13)
SYMPAIRS = ['AA', 'AB', 'AC', 'BB', 'BC', 'CC']
TA = ((0, (2, 3)), 1)
TB = (0, (1, (2, 3)))
path_count = 0
radii = []


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def symbol_feature(a,b):
    v = [0]*7
    if a != '-' and b != '-':
        v[SYMPAIRS.index(''.join(sorted((a,b))))] = 1
    return v


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def certificate_margin(winner, loser):
    difference = [x-y for x,y in zip(winner,loser)]
    gap = dot(difference,PARAM)
    assert gap>0
    denominator = sum(abs(x) for x in difference)
    radii.append(Fraction(gap, denominator))


def align(P,Q,strict=True):
    global path_count
    m,n = len(P[0]),len(Q[0]); pq = len(P)*len(Q)
    candidates = []
    for r in range(1,min(m,n)+1):
        for I in combinations(range(m),r):
            for J in combinations(range(n),r):
                if I[0] and J[0]: continue
                if I[-1]!=m-1 and J[-1]!=n-1: continue
                feat = (0,)*7
                for i,j in zip(I,J):
                    for a in P:
                        for b in Q:
                            feat = add(feat,symbol_feature(a[i],b[j]))
                gaps=sum(i2!=i+1 or j2!=j+1 for i,i2,j,j2 in zip(I,I[1:],J,J[1:]))
                feat=add(feat,(0,0,0,0,0,0,-pq*gaps))
                candidates.append((dot(feat,PARAM),feat,I,J))
    path_count += len(candidates)
    candidates.sort(reverse=True)
    best = candidates[0]
    if strict:
        assert len(candidates)==1 or best[0]>candidates[1][0]
        for other in candidates[1:]: certificate_margin(best[1],other[1])
    else:
        for other in candidates[1:]:
            if other[0]==best[0]:
                assert other[1]==best[1], 'Initial tied optimum has a distinct linear score'
            else:
                certificate_margin(best[1],other[1])
    _,feat,I,J=best
    out=['']*(len(P)+len(Q)); pi=pj=0
    def emit(i,j):
        for a,row in enumerate(P):out[a]+=row[i] if i is not None else '-'
        for b,row in enumerate(Q):out[len(P)+b]+=row[j] if j is not None else '-'
    for i,j in zip(I,J):
        for x in range(pi,i):emit(x,None)
        for y in range(pj,j):emit(None,y)
        emit(i,j); pi=i+1;pj=j+1
    for x in range(pi,m):emit(x,None)
    for y in range(pj,n):emit(None,y)
    return out,tuple(Fraction(v,pq) for v in feat)


def progressive(tree):
    if isinstance(tree,int):return [WORDS[tree]],[tree]
    P,ids=progressive(tree[0]);Q,jds=progressive(tree[1])
    R,_=align(P,Q)
    return R,ids+jds


def pair_feature(x,y):
    cols=[(a,b) for a,b in zip(x,y) if a!='-' or b!='-']
    joint=[i for i,(a,b) in enumerate(cols) if a!='-' and b!='-']
    feat=(0,)*7
    for a,b in cols:feat=add(feat,symbol_feature(a,b))
    if joint:
        # Count each internal gap RUN in each row separately.
        gaps=0
        for row in (0,1):
            last=False
            for col in cols[joint[0]:joint[-1]+1]:
                now=col[row]=='-'
                gaps+=now and not last
                last=now
        feat=add(feat,(0,0,0,0,0,0,-gaps))
    return feat


def cluster(features,score_lipschitz=None):
    active=[((i,),i) for i in range(4)]
    while len(active)>1:
        candidates=[]
        for a,b in combinations(range(len(active)),2):
            A,_=active[a];B,_=active[b];feat=(0,)*7
            for i in A:
                for j in B:feat=add(feat,features[min(i,j),max(i,j)])
            feat=tuple(Fraction(v,len(A)*len(B)) for v in feat)
            candidates.append((dot(feat,PARAM),feat,a,b))
        candidates.sort(reverse=True)
        _,feat,a,b=candidates[0]
        for other in candidates[1:]:
            if score_lipschitz is None:
                certificate_margin(feat,other[1])
            else:
                gap=dot(feat,PARAM)-other[0]
                assert gap>0
                radii.append(Fraction(gap,2*score_lipschitz))
        A,ta=active[a];B,tb=active[b]
        new=(tuple(sorted(A+B)),(ta,tb))
        active=[v for i,v in enumerate(active) if i not in (a,b)]+[new]
        active.sort(key=lambda x:x[0])
    return active[0][1]


def run():
    initial={}
    for i,j in combinations(range(4),2):
        _,initial[i,j]=align([WORDS[i]],[WORDS[j]],strict=False)
    # Tied initial paths have identical score vectors, so the exact score
    # features are stable in the certified box despite the path tie.
    assert cluster(initial)==TA
    traces=[]
    for T,expected in ((TA,TB),(TB,TA)):
        rows,ids=progressive(T)
        rows=[rows[ids.index(i)] for i in range(4)]
        feats={(i,j):pair_feature(rows[i],rows[j]) for i,j in combinations(range(4),2)}
        assert cluster(feats)==expected
        traces.append({'rows':rows,'pair_scores':{str(k):dot(v,PARAM) for k,v in feats.items()},'SP':sum(dot(v,PARAM) for v in feats.values())})
    return {'paths_enumerated':path_count,'strict_comparisons':len(radii),'minimum_parameter_radius':str(min(radii)),'traces':traces}


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
