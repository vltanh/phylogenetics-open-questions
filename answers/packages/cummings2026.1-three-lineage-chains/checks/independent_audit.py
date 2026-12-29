from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from collections import defaultdict

def rate(k): return F(k*(k-1),2)
def death(n,k,z):
    num=F(1)
    for j in range(k+1,n+1): num*=rate(j)
    out=F(0)
    for j in range(k,n+1):
        den=F(1)
        for h in range(k,n+1):
            if h!=j: den*=rate(h)-rate(j)
        out+=z**int(rate(j))/den
    return num*out
def ordered(items):return tuple(sorted(items,key=repr))
def merge(a,b):return ordered((a,b))
@lru_cache(None)
def jump(f,k):
    if len(f)==k:return {f:F(1)}
    ans=defaultdict(F)
    for i,j in combinations(range(len(f)),2):
        g=ordered([x for h,x in enumerate(f) if h not in (i,j)]+[merge(f[i],f[j])])
        for h,w in jump(g,k).items(): ans[h]+=w/rate(len(f))
    return {g:w for g,w in ans.items() if w}
@lru_cache(None)
def edge(f,z):
    if not f:return {():F(1)}
    ans=defaultdict(F)
    for k in range(1,len(f)+1):
        for g,w in jump(f,k).items():ans[g]+=death(len(f),k,z)*w
    return {g:w for g,w in ans.items() if w}
@lru_cache(None)
def bubble(f,p,x,y):
    ans=defaultdict(F)
    for choose in product((False,True),repeat=len(f)):
        l=ordered(t for t,b in zip(f,choose) if b)
        r=ordered(t for t,b in zip(f,choose) if not b)
        prob=p**len(l)*(1-p)**len(r)
        for a,wa in edge(l,x).items():
            for b,wb in edge(r,y).items():ans[ordered(a+b)]+=prob*wa*wb
    return {g:w for g,w in ans.items() if w}
def step(law,kernel):
    ans=defaultdict(F)
    for f,w in law.items():
        for g,v in kernel(f).items():ans[g]+=w*v
    return {g:w for g,w in ans.items() if w}
def is_middle_leaf(tree,label=4):
    adj={};counter=[10]
    def build(t):
        if isinstance(t,int):adj.setdefault(t,set());return t
        v=counter[0];counter[0]+=1;adj[v]=set()
        for ch in t:
            u=build(ch);adj[u].add(v);adj[v].add(u)
        return v
    root=build(tree)
    a,b=tuple(adj[root]);adj[a].remove(root);adj[b].remove(root)
    adj[a].add(b);adj[b].add(a);del adj[root]
    near=next(iter(adj[label]))
    return not any(v!=label and v<5 for v in adj[near])
def complete(law):
    out=defaultdict(F)
    for f,w in law.items():
        for g,p in edge(ordered(f+(4,)),F(0)).items():out[g[0]]+=w*p
    assert sum(out.values())==1
    return dict(out)
def chain(c,d):
    law={(0,1,2,3):F(1)}
    for fn in [lambda f:bubble(f,*c),lambda f:edge(f,F(1,2)),
               lambda f:bubble(f,*d),lambda f:edge(f,F(1,2))]:
        law=step(law,fn)
    return complete(law)
if __name__=='__main__':
    C=(F(1,2),F(1,2),F(1,2));D=(F(1,2),F(1,4),F(3,4))
    a=chain(C,D);b=chain(D,C)
    pa=sum(p for t,p in a.items() if is_middle_leaf(t))
    pb=sum(p for t,p in b.items() if is_middle_leaf(t))
    print('rooted_support',len(a),len(b))
    print('middle probabilities',pa,pb)
    print('conditional difference',pa-pb)
    print('positive graft difference',(pa-pb)/1024)
    assert pa-pb==F(4705859,201326592)
    print('independent labelled-forest audit passed')
