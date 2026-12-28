"""Verify actual opposing trees encoded by cherry deletions for the six-leaf lower bound."""
import gzip,json
from itertools import combinations
from pathlib import Path
from trees import hosts,profile


def decode(n,code):
    left=set(range(n))
    for a,b in code:
        assert a in left and b in left and a!=b
        left.remove(a)
    assert len(left)==3
    tree=[(i,-1) for i in left]
    for j,(a,b) in enumerate(reversed(code),start=2):
        edge=next(e for e in tree if b in e)
        tree.remove(edge)
        x,y=edge
        tree.extend([(x,-j),(y,-j),(a,-j)])
    return tree


def main():
    data=json.loads(gzip.decompress((Path(__file__).parent/'six-opponents.json.gz').read_bytes()))
    n=data['n']
    assert n == 17
    shapes=hosts(n)
    assert len(shapes)==len(data['opponents'])
    for tree,code in zip(shapes,data['opponents']):
        a,b=profile(tree,n),profile(decode(n,code),n)
        # Disagreeing quartets forbid all their six-element supersets.
        covered=set();all_labels=set(range(n))
        for q in a:
            if a[q]==b[q]:continue
            base=sum(1<<x for x in q)
            for i,j in combinations(all_labels.difference(q),2):
                covered.add(base|(1<<i)|(1<<j))
        from math import comb
        assert len(covered)==comb(n,6)
    print('six-leaf avoiding opponents:',len(shapes),'host leaf count:',n)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled')
    main()
