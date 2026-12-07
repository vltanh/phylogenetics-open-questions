"""Independent small graph counts, local orbit counts, and published aggregate checks."""
from itertools import permutations,combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'algorithm'))
from splits import encode,decode,circular,theta,theta_count,fiber


def graph_keys(n,r):
    t=n+2*r-2
    degrees=[1]*n+[3]*t
    edges=[]
    by_code={}
    def fill(i):
        if i==len(degrees):
            try:
                code=encode(edges,range(n))
            except ValueError:
                return
            # Direct minimum adjacency code under permutations of unlabelled internal vertices.
            def key(order):
                f=tuple(range(n))+order
                return tuple(sorted(tuple(sorted((f[a],f[b]))) for a,b in edges))
            k=min(key(order) for order in permutations(range(n,n+t)))
            reprcode=repr(code)
            assert by_code.setdefault(reprcode,k)==k
            data=decode(code)
            assert encode(data['edges'],data['leaves'])==code
            return
        choices=[j for j in range(i+1,len(degrees)) if degrees[j]]
        for nbr in combinations(choices,degrees[i]):
            for v in nbr:
                degrees[v]-=1
                edges.append((i,v))
            fill(i+1)
            for v in nbr:
                degrees[v]+=1
                edges.pop()
    fill(0)
    assert len(set(by_code.values()))==len(by_code)
    return len(by_code)


def skeletons(n):
    full=(1<<n)-2
    initial={full,*[1<<i for i in range(1,n)]}
    extra=[a for a in range(2,full,2) if a.bit_count()>1]
    def build(selected,rest):
        yield sorted(initial|selected)
        for i,a in enumerate(rest):
            allowed=[b for b in rest[i+1:] if a&b in (0,a,b)]
            yield from build(selected|{a},allowed)
    yield from build(set(),extra)


def word_count(d):
    local=set()
    for p in permutations(range(d)):
        for i in range(d+1):
            for j in range(i,d+1):
                words=(p[:i],p[i:j],p[j:])
                if sum(not w for w in words)<=1:
                    local.add(theta(words))
    return len(local)


if __name__=='__main__':
    for d in range(2,8):
        assert word_count(d)==theta_count(d)
    for n in (2,3):
        for r in range(3):
            direct=graph_keys(n,r)
            formula=sum(fiber(n,s,r)[r] for s in skeletons(n))
            assert direct==formula,(n,r,direct,formula)
            print(n,r,direct)
    totals=[]
    for n in range(2,7):
        totals.append(sum(sum(fiber(n,s,2*n,False)) for s in skeletons(n)))
    print('Three-exit numerical totals:',totals)
    assert totals==[1,6,135,5052,264270]
    code={'n':5,'splits':[2,4,6,8,16,30],'diamonds':[[6,3],[30,2]],
          'nodes':[[6,'theta',[[],[2],[4,25]]],[30,'cycle',[1,6,8,16]]]}
    # Node 6 has parent side 25 and children 2,4.
    data=decode(code)
    canonical=encode(data['edges'],data['leaves'])
    assert encode(**decode(canonical))==canonical
    print('All local orbit counts, direct graph cells and serial diamond round trips agree.')
    long_chain={'n':2,'splits':[2],'diamonds':[[2,1100]],'nodes':[]}
    assert encode(**decode(long_chain))==long_chain
    print('A chain of 1100 diamonds round trips without recursion.')
