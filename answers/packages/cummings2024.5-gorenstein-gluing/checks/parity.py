#!/usr/bin/env python3
"""Independent exact binary-equation checks of the block-tree count.
The matrix uses every actual block port, with one parity equation per block
and the actual matching/forced equations at each gluing. It does not use
component counts to solve the equations.
"""
import itertools
import json
import random
from pathlib import Path


def tree_from_prufer(code, n):
    degree=[1]*n
    for x in code:degree[x]+=1
    edges=[]
    for x in code:
        leaf=next(i for i,d in enumerate(degree) if d==1)
        edges.append((leaf,x));degree[leaf]-=1;degree[x]-=1
    rest=[i for i,d in enumerate(degree) if d==1]
    if n>1:edges.append(tuple(rest))
    return edges


def make_ports(arities,edges,special_choice):
    """Each size5 block has special port0; choice=-1 keeps it free.
    Otherwise choice selects one incident edge to use port0.
    """
    incident=[[] for _ in arities]
    for k,(u,v) in enumerate(edges):incident[u].append(k);incident[v].append(k)
    ports={}
    for v,(m,inc) in enumerate(zip(arities,incident)):
        assert len(inc)<=m
        chosen=special_choice[v] if m==5 else -1
        available=list(range(1,m)) if m==5 else list(range(m))
        if m==5 and len(inc)==m:assert chosen in inc
        for e in inc:
            if e==chosen:ports[v,e]=0
            else:ports[v,e]=available.pop(0)
    return [(u,ports[u,k],v,ports[v,k]) for k,(u,v) in enumerate(edges)]


def equation_count(arities,gluing):
    offsets=[];total=0
    for m in arities:offsets.append(total);total+=m
    rows=[]
    for v,m in enumerate(arities):rows.append((((1<<m)-1)<<offsets[v],0))
    for u,pu,v,pv in gluing:
        su=arities[u]==5 and pu==0
        sv=arities[v]==5 and pv==0
        iu,iv=offsets[u]+pu,offsets[v]+pv
        if su==sv:rows.append(((1<<iu)|(1<<iv),0))
        else:
            rows.append((1<<iu,0 if su else 1))
            rows.append((1<<iv,0 if sv else 1))
    pivots={}
    for mask,b in rows:
        while mask:
            k=mask.bit_length()-1
            if k in pivots:
                pm,pb=pivots[k];mask^=pm;b^=pb
            else:pivots[k]=(mask,b);break
        if not mask and b:return 0
    return 1<<(total-len(pivots))


def predicted(arities,gluing):
    n=len(arities);parent=list(range(n));used=[set() for _ in arities];bad=[]
    def root(v):
        while parent[v]!=v:v=parent[v]
        return v
    for u,pu,v,pv in gluing:
        used[u].add(pu);used[v].add(pv)
        su=arities[u]==5 and pu==0
        sv=arities[v]==5 and pv==0
        if su==sv:parent[root(u)]=root(v)
        else:bad.append((u,pu,v,pv))
    free={}
    for v,m in enumerate(arities):free[root(v)]=free.get(root(v),0)+m-len(used[v])
    L=sum(free.values());c=sum(f>0 for f in free.values())
    assert L==2*n+2+sum(m==5 for m in arities)
    return 1<<(L-c), len(bad), L, c, sum(f==0 for f in free.values())


def brute_patterns(arities,gluing):
    pools=[[p for p in itertools.product((0,1),repeat=m) if sum(p)%2==0] for m in arities]
    count=0
    for patterns in itertools.product(*pools):
        if all(3+int(arities[u]==5 and pu==0)+patterns[u][pu]
               ==3+int(arities[v]==5 and pv==0)+patterns[v][pv]
               for u,pu,v,pv in gluing):count+=1
    return count


def check(arities,edges,choice,brute):
    gluing=make_ports(arities,edges,choice)
    expected,bad,L,c,leafless=predicted(arities,gluing)
    actual=equation_count(arities,gluing)
    assert actual==expected,(arities,gluing,actual,expected)
    if brute:assert brute_patterns(arities,gluing)==actual
    if bad:assert L>=7 and L-c>=5 and actual>=32
    return bad,leafless


def main():
    exact=brute=bad=leafless=0
    for n in (1,2,3):
        codes=itertools.product(range(n),repeat=max(0,n-2))
        for code in codes:
            edges=tree_from_prufer(code,n)
            incident=[[k for k,e in enumerate(edges) if v in e] for v in range(n)]
            for arities in itertools.product((4,5),repeat=n):
                choices=[[-1]+incident[v] if m==5 else [-1] for v,m in enumerate(arities)]
                for choice in itertools.product(*choices):
                    b,l=check(arities,edges,choice,True)
                    exact+=1;brute+=1;bad+=bool(b);leafless+=l
    rng=random.Random(20261129)
    for _ in range(300):
        n=rng.randrange(4,18)
        while True:
            edges=tree_from_prufer([rng.randrange(n) for _ in range(n-2)],n)
            incident=[[k for k,e in enumerate(edges) if v in e] for v in range(n)]
            if max(map(len,incident))<=5:break
        arities=[5 if len(inc)==5 else rng.choice((4,5)) for inc in incident]
        choices=[rng.choice(([-1] if len(incident[v])<5 else [])+incident[v])
                 if m==5 else -1 for v,m in enumerate(arities)]
        b,l=check(arities,edges,choices,False)
        exact+=1;bad+=bool(b);leafless+=l
    # A leafless balanced central4 with four special5 neighbours.
    a=[4,5,5,5,5];e=[(0,i) for i in range(1,5)];ch=[-1,0,1,2,3]
    b,l=check(a,e,ch,False);exact+=1;bad+=bool(b);leafless+=l
    assert l==1
    # A leafless central5: its special port has forced0, other four forced1.
    a=[5,4,5,5,5,5];e=[(0,i) for i in range(1,6)];ch=[0,-1,1,2,3,4]
    b,l=check(a,e,ch,False);exact+=1;bad+=bool(b);leafless+=l
    assert l==1
    data={'exact_linear_systems':exact,'direct_even_pattern_enumerations':brute,
          'mismatched_examples':bad,'leafless_components_exercised':leafless,
          'max_block_count':17,'seed':20261129,
          'status':'All exact counts equal the general formula; no probabilistic rank tests.'}
    Path(__file__).with_name('parity-certificate.json').write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(data,indent=2))

if __name__=='__main__':main()
