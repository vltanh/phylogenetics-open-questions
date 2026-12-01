"""Independent checks of generator scores, finite extrema and exact rational inequalities."""
import csv
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations,combinations_with_replacement,product
from math import comb
from pathlib import Path
from random import Random
from generators import generators,coefficients,switches

def direct_scores(E,terminal,positions):
    """Enumerate complete switching clades for one decorated module, without local 3-side counts."""
    seen={q:set() for q in combinations(range(len(positions)),3)}
    for parent,leaves in switches(E,terminal,positions):
        depths={}
        below={}
        for i,v in enumerate(leaves):
            while True:
                below.setdefault(v,set()).add(i)
                if v not in parent:
                    break
                v=parent[v]
        for q,res in seen.items():
            for i,j,h in [(q[0],q[1],q[2]),(q[0],q[2],q[1]),(q[1],q[2],q[0])]:
                if any(i in C and j in C and h not in C for C in below.values()):
                    res.add((i,j))
    return {q:len(res)-1 for q,res in seen.items()}


def total_bonus(E,positions,weights):
    terminal,ds,rs=coefficients(E)
    sums=[0]*(len(E)+len(terminal))
    pairs=[0]*len(sums)
    for s,a in zip(positions,weights):
        pairs[s]+=a*sums[s]
        sums[s]+=a
    known=sum(v*sums[i]*sums[j]*sums[k] for i,j,k,v in ds)
    known+=sum(v*pairs[i]*sums[j] for i,j,v in rs)
    direct=sum(b*weights[i]*weights[j]*weights[k]
               for (i,j,k),b in direct_scores(E,terminal,positions).items())
    assert known==direct


def compositions(n,m):
    if m==0:
        if n==0: yield ()
    else:
        for a in range(1,n-m+2):
            for rest in compositions(n-a,m-1):
                yield (a,*rest)


def exhaustive(level,max_n,gs):
    """Enumerate ordered exits, exact compositions, and whole module switchings at n<=5."""
    best=[0]*(max_n+1)
    for n in range(3,max_n+1):
        best[n]=max(best[i]+best[n-i] for i in range(1,n))
        for r in range(1,level+1):
            for E in gs[r]:
                F=sorted({y for _,y in E}-{x for x,_ in E})
                v=len(E)
                sinks=tuple(range(v,v+len(F)))
                for length in range(max(0,2-len(F)),n-len(F)+1):
                    for sides in combinations_with_replacement(range(v),length):
                        placed=sides+sinks
                        hits=direct_scores(E,F,placed)
                        weights=list(compositions(n,len(placed)))
                        for S in weights:
                            val=sum(best[a] for a in S)
                            val+=sum(w*S[i]*S[j]*S[k] for (i,j,k),w in hits.items())
                            best[n]=max(best[n],val)
    return [best[n]+comb(n,3) for n in range(3,max_n+1)]


if __name__=='__main__':
    base=Path(__file__).parent
    gs={r:generators(r) for r in [1,2,3]}
    assert [len(z) for z in gs.values()]==[1,4,65]
    tables={r:[int(row['displayed']) for row in csv.DictReader((base/f'level{r}.csv').open())] for r in gs}
    S=[0,0,0]
    for n in range(3,46):
        S.append(max(comb(a,3)+2*comb(a,2)*(n-a)+a*comb(n-a,2)+S[n-a] for a in range(1,n+1)))
    assert S[3:]==tables[1]
    for r in gs:
        assert exhaustive(r,5,gs)==tables[r][:3]
    rng=Random(241127)
    checked=0
    for r,L in gs.items():
        for E in L:
            terminal=sorted({y for _,y in E}-{x for x,_ in E})
            for _ in range(4):
                pos=sorted(rng.randrange(len(E)) for _ in range(5))+list(range(len(E),len(E)+len(terminal)))
                total_bonus(E,pos,[rng.randrange(1,5) for _ in pos])
                checked+=1
    for k,expected in [(3,Q(121,183)),(4,Q(113,159)),(5,Q(379,507))]:
        b=Q(1,k+2);f=1-k*b
        q=(2*k*b*b*(1-b)+f*f*k*b+Q(2,3)*f**3)/(1-k*b**3)
        assert 1-q==expected
    for n in range(3,20):
        for parts in range(1,min(n,5)+1):
            for S in compositions(n,parts):
                for beta,L in [(Q(1,13),Q(2,11)),(Q(1,3),Q(1,7)),(Q(0),Q(3,2))]:
                    assert sum(beta*a**3-L*a*a/2 for a in S)<=max(0,beta*n**3-L*n*n/2)
    print('1, 4, 65 generators; 43 published level-1 recurrence values; full independent exhaustive optima on 3–5 taxa at levels 1–3.')
    print(f'{checked} random weighted module scores via complete switchings, three exact rail fractions and rational endpoint inequalities.')
