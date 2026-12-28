"""Independent finite checks for multivalued local obstructions."""
from itertools import combinations, product
from random import Random
from fractions import Fraction as Q
from multivalued_obstructions import strict_choice, local_obstructions, disjoint_packing

values=[Q(1),Q(2),Q(3),Q(4)]
count={'singleton_triples':0,'multivalued_triples':0,'planted_trees':0,'packing':0}
for A,B,C in product(range(1,16),repeat=3):
    sets=[frozenset(values[k] for k in range(4) if mask>>k&1)
          for mask in (A,B,C)]
    brute=any(sorted(t)[0]<sorted(t)[1]==sorted(t)[2]
              for t in product(*sets))
    ans=strict_choice(*sets)
    assert (ans is not None)==brute
    if ans is not None:
        assert all(ans[i] in sets[i] for i in range(3))
        assert sorted(ans)[0]<sorted(ans)[1]==sorted(ans)[2]
    count['multivalued_triples']+=1
for a,b,c in product(values,repeat=3):
    expected=sorted([a,b,c])[0]<sorted([a,b,c])[1]==sorted([a,b,c])[2]
    assert (strict_choice({a},{b},{c}) is not None)==expected
    count['singleton_triples']+=1

rng=Random(20261130)
for n in range(3,14):
    for trial in range(100):
        blocks=[{i} for i in range(n)]
        d=[[Q(0)]*n for _ in range(n)]
        level=0
        while len(blocks)>1:
            i,j=rng.sample(range(len(blocks)),2)
            if i>j:i,j=j,i
            B=blocks.pop(j);A=blocks.pop(i)
            level+=rng.randrange(1,4)
            for a in A:
                for b in B:d[a][b]=d[b][a]=Q(2*level)
            blocks.append(A|B)
        extra={Q(rng.randrange(1,100)) for _ in range(rng.randrange(3))}
        D=[[frozenset() for _ in range(n)] for _ in range(n)]
        for a,b in combinations(range(n),2):
            D[a][b]=D[b][a]=frozenset({d[a][b]}|extra)
        assert not local_obstructions(D)
        count['planted_trees']+=1
        for a,b in combinations(range(n),2):
            val=Q(rng.randrange(1,6))
            D[a][b]=D[b][a]=frozenset({val})
        H=local_obstructions(D)
        P=disjoint_packing(H)
        assert all(set(x).isdisjoint(y) for x,y in combinations(P,2))
        if n<=9:
            optimum=min(k for k in range(n+1)
                  if any(all(not set(t).isdisjoint(K) for t in H)
                         for K in combinations(range(n),k)))
            assert optimum>=len(P)
        count['packing']+=1
print(count)
