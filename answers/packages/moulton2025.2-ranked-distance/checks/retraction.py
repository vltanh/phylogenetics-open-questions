"""Exact exhaustive nonexistence of a single rankwise monotone retraction on four taxa."""
from surplus import successors
from collections import defaultdict


def check(n=4):
    base=tuple(1<<i for i in range(n))
    layers=[{base}]
    neighbors=defaultdict(dict)
    for i in range(n-1):
        above=set()
        for x in layers[-1]:
            for y in successors(x):
                above.add(y)
                neighbors[x][y]=True
                neighbors[y][x]=False
        layers.append(above)
    def ispart(p):
        return sum(x.bit_count() for x in p)==n
    domains={}
    for layer in layers:
        parts=frozenset(p for p in layer if ispart(p))
        for c in layer:
            domains[c]=frozenset([c]) if ispart(c) else parts

    def refines(p,q):
        return all(any(x&y==x for y in q) for x in p)
    visits=[0]
    def solve(dom):
        visits[0]+=1
        while True:
            changed=False
            for x,nbrs in neighbors.items():
                for y,up in nbrs.items():
                    allowed=frozenset(p for p in dom[x] if any(
                        refines(p,q) if up else refines(q,p) for q in dom[y]))
                    if not allowed:return False
                    if allowed!=dom[x]:dom[x]=allowed;changed=True
            if not changed:break
        ambiguous=[x for x in dom if len(dom[x])>1]
        if not ambiguous:return True
        x=min(ambiguous,key=lambda x:(len(dom[x]),x))
        for p in sorted(dom[x]):
            child=dom.copy();child[x]=frozenset([p])
            if solve(child):return True
        return False
    assert not solve(domains.copy())
    print('no rankwise retraction:',len(domains),'systems,',visits[0],'search nodes')


if __name__=='__main__':check()
