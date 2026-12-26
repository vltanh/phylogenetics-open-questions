from collections import Counter
from itertools import permutations, combinations_with_replacement
from random import Random

def adj(p):
    def tail(x): return (abs(x), int(x > 0))
    def head(x): return (abs(x), int(x < 0))
    return frozenset(tuple(sorted((tail(x), head(y)))) for x, y in zip(p, p[1:]))

def dist(a,b): return len(a-b)
def weights(sets): return Counter(e for a in sets for e in a)
def lower(sets): return 2*len(sets[0])-sum(w-1 for w in weights(sets).values())
def loss(c,sets): return sum(dist(c,a) for a in sets)
def slack(c,sets):
    w=weights(sets)
    return sum(e not in w for e in c)+sum(v-1 for e,v in w.items() if e not in c)

def reduce(triple):
    q=len(triple[0])
    return [tuple(j*q+x for j in range(3) for x in triple[(i+j)%3]) for i in range(3)]

def supported_paths(inputs):
    succ={u:set() for u in inputs[0]}
    for a in inputs:
        for u,v in zip(a,a[1:]): succ[u].add(v)
    s,t=inputs[0][0],inputs[0][-1]
    def visit(path,left):
        if not left:
            if path[-1]==t: yield tuple(path)
            return
        for v in sorted(succ[path[-1]] & left):
            if v!=t or len(left)==1:
                yield from visit(path+[v],left-{v})
    yield from visit([s],set(succ)-{s})

def check():
    rng=Random(203020)
    cases=yes=no=checks=0
    for m in (2,3,4,5,6):
        orders=[(1,*p,m+1) for p in permutations(range(2,m+1))]
        if len(orders)<=6: triples=combinations_with_replacement(orders,3)
        else: triples=(tuple(rng.choice(orders) for _ in range(3)) for _ in range(80))
        for triple in triples:
            A=list(map(adj,triple)); L=lower(A)
            source=[p for p in orders if loss(adj(p),A)==L]
            B=reduce(triple); E=list(map(adj,B)); assert lower(E)==3*L
            found=next((p for p in supported_paths(B) if max(dist(adj(p),a) for a in E)<=L),None)
            assert bool(source)==(found is not None), (triple,L)
            if source:
                c=adj(reduce((source[0],)*3)[0]); assert all(dist(c,a)==L for a in E); yes+=1
            else: no+=1
            for _ in range(4):
                mid=list(B[0][1:-1]); rng.shuffle(mid)
                mid=[x if rng.randrange(2) else -x for x in mid]
                c=adj((B[0][0],*mid,B[0][-1])); assert loss(c,E)==3*L+slack(c,E); checks+=1
            cases+=1
    print(f'{cases} source triples ({yes} yes, {no} no); {checks} signed slack checks passed')
if __name__=='__main__': check()
