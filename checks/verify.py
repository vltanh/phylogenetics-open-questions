from itertools import combinations,product
from random import Random
from secondary import coalesced,constructed,secondary

EDGE=[[0,0,1,2],[0,1,0,1],[1,0,1,0],[2,1,0,0]]
GUARD=(1,0,0,1)


def repairs(cuts,edges):
    out=list(cuts)
    for v,old in enumerate(out):
        if old in (1,2):
            continue
        nbr=[j if i==v else i for i,j in edges if v in (i,j)]
        best=min((1,2),key=lambda c:sum(EDGE[c][out[j]] for j in nbr))
        assert sum(EDGE[best][out[j]] for j in nbr)<=1
        out[v]=best
    return out


def main():
    rng=Random(199601)
    instances=assignments=0
    for n in range(1,6):
        universe=list(combinations(range(n),2))
        masks=(range(1<<len(universe)) if n<=4
               else sorted({rng.randrange(1<<len(universe)) for _ in range(40)}))
        for mask in masks:
            edges=[e for bit,e in enumerate(universe) if mask>>bit&1]
            if max(sum(v in e for e in edges) for v in range(n))>3:
                continue
            for uniform in (False,True):
                words,weights,d=constructed(n,edges,uniform)
                symbols=[None]+list({a for w in words for a in w})
                assert all(d(a,b)<=d(a,c)+d(c,b) for a,b,c in product(symbols,repeat=3))
                tabs={(i,j):secondary(words[i],words[j],d) for i,j in weights if weights[i,j]}
                assert all(tuple(tabs[0,i+1][2])==GUARD for i in range(n))
                for i,j in universe:
                    if (i,j) in edges:
                        assert tabs[i+1,j+1]==EDGE
                    elif uniform:
                        assert not any(any(r) for r in tabs[i+1,j+1])
                optimum=min(sum(b[i]==b[j] for i,j in edges) for b in product((1,2),repeat=n))
                best=10**6
                for cuts in product(range(4),repeat=n):
                    allcuts=(2,)+cuts
                    value=sum(t[allcuts[i]][allcuts[j]] for (i,j),t in tabs.items())
                    end=repairs(cuts,edges)
                    uncut=sum(end[i]==end[j] for i,j in edges)
                    assert optimum<=uncut<=value
                    best=min(best,value)
                    assignments+=1
                assert best==optimum
                instances+=1
    def d(a,b):return int(a!=b)
    for _ in range(40):
        pool=[tuple(rng.choice('AB') for _ in range(rng.randrange(1,4))) for _ in range(3)]
        words=[('A','A')]+[rng.choice(pool) for _ in range(5)]
        factors=[rng.randrange(4) for _ in words]
        result,witness=coalesced(words,d,factors,1)
        tables=[(i,j,factors[i]*factors[j],secondary(words[i],words[j],d))
                for i,j in combinations(range(len(words)),2)]
        def val(c):return sum(w*t[c[i]][c[j]] for i,j,w,t in tables)
        assert result==val(witness)==min(val((1,)+r) for r in product(
            *(range(len(w)+1) for w in words[1:])))
    print(f'{instances} reduction instances; {assignments} cut assignments repaired; 40 exact type-coalescing instances.')
if __name__=='__main__':
    main()
