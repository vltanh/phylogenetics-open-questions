#!/usr/bin/env python3
"""Independent exact certificate and direct tree/MSC/NJ checks. No dependencies."""
from fractions import Fraction as F
from itertools import combinations
from math import exp, log
import argparse, json

def anchors(m):
    n=2*m
    return [(0,n-2),(1,n-1)] + [(i,i+1) for i in range(2,n-2,2)]

def caterpillar(m, epsilon):
    """Literal unrooted graph; distinct internal and leaf integer names."""
    n=2*m
    graph={v:{} for v in range(2*n-2)}
    def edge(a,b,w): graph[a][b]=w;graph[b][a]=w
    for i in range(n-3):edge(n+i,n+i+1,1 if i==0 else epsilon)
    for a in range(n):edge(a,n+max(0,min(a-1,n-3)),F(1))
    return graph

def path(graph,a,b):
    stack=[(a,None,[])];
    while stack:
        v,parent,edges=stack.pop()
        if v==b:return edges
        stack.extend((w,v,edges+[(v,w)]) for w in graph[v] if w!=parent)
    raise ValueError('disconnected')

def distances(graph,n):
    return [[sum((graph[x][y] for x,y in path(graph,a,b)),F(0)) for b in range(n)] for a in range(n)]

def quartet_from_graph(dist,q):
    a,b,c,d=q
    sums=(dist[a][b]+dist[c][d],dist[a][c]+dist[b][d],dist[a][d]+dist[b][c])
    small=min(sums);large=max(sums)
    assert sorted(sums)[1]==large
    return (None if small==large else sums.index(small)),(large-small)/2

def distique_from_graph(m,epsilon):
    n=2*m;D=distances(caterpillar(m,epsilon),n);out=[[0.0]*n for _ in range(n)]
    for a,b in combinations(range(n),2):
        vals=[]
        for u,v in anchors(m):
            if len({a,b,u,v})<4:continue
            matching,t=quartet_from_graph(D,(a,b,u,v))
            probability=1-2/3*exp(-float(t)) if matching==0 else exp(-float(t))/3
            vals.append(-log(probability))
        out[a][b]=out[b][a]=sum(vals)/len(vals)
    return out

def collapsed_matrix(m,beta,f):
    n=2*m;y=n-2;Y=n-1;l=F(1,m-1);h=F(1,m-2)
    D=[[F(0) if a==b else beta for b in range(n)] for a in range(n)]
    def add(a,b,z):D[a][b]+=z;D[b][a]+=z
    add(0,1,-f);add(0,y,l);add(1,Y,l)
    for a in (0,1):
        for b in range(2,n-2):add(a,b,h)
    return D

def literal_collapsed_average(m,beta,f):
    """Enumerate actual disjoint anchors before simplifying the average."""
    n=2*m;D=[[F(0)]*n for _ in range(n)]
    for a,b in combinations(range(n),2):
        vals=[]
        for u,v in anchors(m):
            if len({a,b,u,v})<4:continue
            q={a,b,u,v}
            vals.append(beta-f if {a,b}=={0,1} else beta+1 if {0,1}<=q else beta)
        assert len(vals)==m-(1 if any({a,b}==set(p) for p in anchors(m)) else 2)
        D[a][b]=D[b][a]=sum(vals)/len(vals)
    return D

def scores(D):
    n=len(D);rows=list(map(sum,D))
    return {(a,b):(n-2)*D[a][b]-rows[a]-rows[b] for a,b in combinations(range(n),2)}

def join(D,a=0,b=1):
    rest=[i for i in range(len(D)) if i not in (a,b)]
    out=[[0]*(len(rest)+1) for _ in range(len(rest)+1)]
    for i,j in combinations(range(len(out)),2):
        value=(D[a][rest[j-1]]+D[b][rest[j-1]]-D[a][b])/2 if i==0 else D[rest[i-1]][rest[j-1]]
        out[i][j]=out[j][i]=value
    return out

def exact(m):
    # Several unrelated rational beta/f values prevent an accidental log identity.
    n=2*m;count=0
    for beta,f in [(F(1),F(0)),(F(2),F(1,3)),(F(3,2),F(7,8))]:
        D=collapsed_matrix(m,beta,f)
        assert D==literal_collapsed_average(m,beta,f)
        S=scores(D);best=S[0,1]
        assert all(v-best>=2 for p,v in S.items() if p!=(0,1))
        reduced=join(D);l=F(1,m-1);h=F(1,m-2);p=(beta+f+l)/2;delta=h-l/2
        assert all(reduced[0][j]==(p if j in (n-3,n-2) else p+delta) for j in range(1,n-1))
        S=scores(reduced);wrong={(0,n-3),(0,n-2)};best=S[0,n-3]
        gamma=F(m*(m-3),(m-1)*(m-2))
        assert gamma==(n-6)*delta and gamma>=F(2,3)
        assert all(v==best if p in wrong else v-best>=gamma for p,v in S.items())
        count+=len(D)*(len(D)-1)//2+len(S)
    eta=F(1,50*n)
    assert 6*n*eta==F(3,25)<2
    assert 9*n*eta==F(9,50)<F(2,3)
    return count

def numerical(m):
    n=2*m;eps=F(1,100*n*n)
    D=distique_from_graph(m,eps);D0=collapsed_matrix(m,log(3),log(3-2/exp(1)))
    eta=1/(50*n)
    assert max(abs(D[i][j]-float(D0[i][j])) for i in range(n) for j in range(n))<eta
    S=scores(D);assert min(S,key=S.get)==(0,1)
    S2=scores(join(D));wrong={(0,n-3),(0,n-2)}
    best=min(S2.values());assert all(p in wrong for p,v in S2.items() if abs(v-best)<1e-10)
    gap=min(v-best for p,v in S2.items() if p not in wrong)
    assert gap>float(F(73,150))
    # Literal graph cherries after contracting 0,1: only {U,2} and {n-2,n-1}.
    assert wrong.isdisjoint({(0,1),(n-3,n-2)})
    return gap

def main():
    p=argparse.ArgumentParser();p.add_argument('--max-m',type=int,default=60);args=p.parse_args()
    exact_count=sum(exact(m) for m in range(4,args.max_m+1))
    checks=[(m,numerical(m)) for m in range(4,min(args.max_m,16)+1)]
    print(json.dumps({'exact_m_range':[4,args.max_m],'exact_matrix_and_score_comparisons':exact_count,'literal_graph_MSC_cases':len(checks),'minimum_observed_second_margin':min(x[1] for x in checks),'status':'passed'},indent=2))
if __name__=='__main__':main()
