"""Test each rank-four two-step alternative on up to six private bottom markers."""
from collections import defaultdict,deque
from itertools import combinations
from surplus import successors


def parts(labels):
    if not labels:yield ();return
    a=labels[0]
    for p in parts(labels[1:]):
        yield (a,)+p
        for i,x in enumerate(p):yield p[:i]+(a|x,)+p[i+1:]


def reduce_triples(c):
    for i,j,k in combinations(range(len(c)),3):
        rest=[x for l,x in enumerate(c) if l not in (i,j,k)]
        for a,b,h in ((c[i],c[j],c[k]),(c[j],c[i],c[k]),(c[i],c[k],c[j])):
            yield tuple(sorted(rest+[a|b,b|h])),(a,b,h)


def expand(p,op):
    a,b,c=op
    parts=[next(x for x in p if x&v) for v in (a,b,c)]
    if len(set(parts))!=3:return None
    i,j,k=parts
    return (tuple(sorted([x for x in p if x not in (i,k)]+[i|k])),
            tuple(sorted([x for x in p if x not in (i,j,k)]+[i|j|k])))


def partition_step(c,d):
    return len(c)==len(d)+1 and all(any(x&y==x for y in d) for x in c)


def close(p,x,y):
    queue=deque([(x,0)])
    visited={x}
    while queue:
        ch,dist=queue.popleft()
        if ch==y:return dist
        if dist==4:continue
        for j in range(1,4):
            for row in successors(ch[j-1]):
                if sum(z.bit_count() for z in row)!=p:continue
                if not partition_step(row,ch[j+1]):continue
                h=ch[:j]+(row,)+ch[j+1:]
                if h not in visited:
                    queue.append((h,dist+1));visited.add(h)
    return 5


if __name__=='__main__':
    checked=0;maxd=0
    for n in (5,6):
        base=tuple(1<<i for i in range(n))
        for block in parts(base):
            if len(block)<5:continue
            p=tuple(sorted(block)); paths=defaultdict(set)
            for c,op1 in reduce_triples(base):
                first=expand(p,op1)
                if not first:continue
                for d,op2 in reduce_triples(c):
                    second=expand(first[-1],op2)
                    if second:paths[d].add((p,)+first+second)
            for group in paths.values():
                for x,y in combinations(sorted(group),2):
                    distance=close(n,x,y)
                    assert distance<=4
                    maxd=max(maxd,distance);checked+=1
    print('distinct rank-four projected alternatives:',checked,'maximum stretch:',maxd)
