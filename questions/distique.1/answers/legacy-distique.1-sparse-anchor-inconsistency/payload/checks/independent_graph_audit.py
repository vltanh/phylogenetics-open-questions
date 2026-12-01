"""Independent DISTIQUE check from weighted graph paths and the MSC quartet law."""
from collections import deque
from itertools import combinations
from math import log, exp
from pathlib import Path
import json

def distances(n,eps):
    graph={}
    def edge(a,b,w):
        graph.setdefault(a,[]).append((b,w));graph.setdefault(b,[]).append((a,w))
    for i in range(n-3):edge(n+i,n+i+1,1 if i==0 else eps)
    edge(0,n,1);edge(1,n,1)
    for i in range(1,n-3):edge(i+1,n+i,1)
    edge(n-2,2*n-3,1);edge(n-1,2*n-3,1)
    D={}
    for x in range(n):
        q=deque([(x,-1,0)])
        while q:
            v,p,d=q.popleft()
            if v<n:D[x,v]=d
            for w,e in graph[v]:
                if w!=p:q.append((w,v,d+e))
    return D

def quartet_probability(D,a,b,u,v):
    s=[D[a,b]+D[u,v],D[a,u]+D[b,v],D[a,v]+D[b,u]]
    t=(max(s)-min(s))/2
    if s[0] <= min(s[1:])+1e-12:return 1-2*exp(-t)/3
    return exp(-t)/3

def anchor_distances(n,eps):
    D=distances(n,eps)
    anchors=[(0,n-2),(1,n-1)]+[(i,i+1) for i in range(2,n-2,2)]
    out={(i,i):0. for i in range(n)};counts={}
    for a,b in combinations(range(n),2):
        vals=[-log(quartet_probability(D,a,b,u,v)) for u,v in anchors if len({a,b,u,v})==4]
        out[a,b]=out[b,a]=sum(vals)/len(vals);counts[a,b]=len(vals)
    return out,counts

def nj_criteria(D,labels):
    rows={a:sum(D[a,b] for b in labels) for a in labels}
    return sorted(((len(labels)-2)*D[a,b]-rows[a]-rows[b],a,b) for a,b in combinations(labels,2))

report=[]
for m in [4,5,6,8,12,20,30]:
    n=2*m;eps=1/(100*n*n)
    D,count=anchor_distances(n,eps);B,_=anchor_distances(n,0)
    q=nj_criteria(D,list(range(n)))
    assert q[0][1:]==(0,1)
    Q0=nj_criteria(B,list(range(n)))
    assert Q0[0][1:]==(0,1) and Q0[1][0]-Q0[0][0]>=2-1e-10
    err=max(abs(D[a,b]-B[a,b]) for a in range(n) for b in range(n))
    assert err <= 1/(50*n)+1e-10
    U=n;after={}
    labels=list(range(2,n))+[U]
    for a in labels:
      for b in labels:
        if a==b:after[a,b]=0
        elif U not in (a,b):after[a,b]=D[a,b]
        else:
            x=b if a==U else a
            after[a,b]=(D[0,x]+D[1,x]-D[0,1])/2
    q2=nj_criteria(after,labels)
    assert set(q2[0][1:]) in [{U,n-2},{U,n-1}]
    first=q2[0][0]
    gamma=min(v for v,a,b in q2 if set((a,b)) not in [{U,n-2},{U,n-1}])-first
    assert gamma >= m*(m-3)/((m-1)*(m-2))-9/50-1e-10
    assert set(count.values())=={m-1,m-2}
    report.append({'m':m,'taxa':n,'epsilon':eps,'first_join':q[0][1:],
       'first_gap':q[1][0]-q[0][0],'second_join':q2[0][1:],'second_gap':gamma,
       'max_entry_perturbation':err,'denominators':sorted(set(count.values()))})
Path(__file__).with_name('independent_graph_audit.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
