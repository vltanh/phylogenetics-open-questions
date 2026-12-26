"""Verify an extremal topology recipe via complete switchings of its decorated root blocks."""
from itertools import chain
from math import comb
from pathlib import Path
import csv,sys
from generators import generators
from verify import direct_scores

level,num,table,recipe=sys.argv[1:]
G=list(chain.from_iterable(generators(k) for k in range(1,int(level)+1)))
rows=list(csv.DictReader(Path(table).open()))
bonus={1:0,2:0}
for line,row in zip(Path(recipe).read_text().splitlines(),rows,strict=True):
    data=iter(map(int,line.split()))
    n,gen=next(data),next(data)
    assert n==int(row['taxa'])
    if gen<0:
        a=next(data)
        val=bonus[a]+bonus[n-a]
    else:
        E=G[gen]
        F=sorted({y for _,y in E}-{x for x,_ in E})
        pos,weights=[],[]
        for s in range(len(E)+len(F)):
            count=next(data)
            assert count>=0 and (s<len(E) or count==1)
            for _ in range(count):
                a=next(data)
                assert 1<=a<n
                pos.append(s)
                weights.append(a)
        assert sum(weights)==n
        val=sum(bonus[a] for a in weights)
        val+=sum(v*weights[i]*weights[j]*weights[k]
                 for (i,j,k),v in direct_scores(E,F,pos).items())
    assert next(data,None) is None
    bonus[n]=val
    assert val+comb(n,3)==int(row['displayed'])
assert len(rows)==int(num)-2
print(f'All {len(rows)} level-{level} attaining topology recipes replayed.')
