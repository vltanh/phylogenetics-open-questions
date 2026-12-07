"""Independent tree-ancestor checks and exhaustive anchor-encoding checks."""
from itertools import combinations, combinations_with_replacement, permutations, product
from random import Random
from graphlib import CycleError, TopologicalSorter
from caterpillar import approximate, event, fits


def subsets(xs):
    for k in range(len(xs)+1):
        yield from combinations(xs,k)


def order(vertices, edges):
    sorter = TopologicalSorter()
    for v in vertices:
        sorter.add(v)
    for u,v in edges:
        sorter.add(v,u)
    try:
        return list(sorter.static_order())
    except CycleError:
        return None


def signature(seq):
    """Trace paths in the actual binary tree, using disjoint vertex identifiers."""
    n = len(seq)
    parent = {}
    if n >= 2:
        for i,x in enumerate(seq):
            parent[x] = n + min(i,n-2)
        for i in range(1,n-1):
            parent[n+i] = n+i-1
    ancestors = {}
    for x in parent.keys() | set(parent.values()) | set(seq):
        trail = [x]
        while trail[-1] in parent:
            trail.append(parent[trail[-1]])
        ancestors[x] = trail
    def lca(p):
        return next(y for y in ancestors[p[0]] if y in ancestors[p[1]])
    return lambda p,q: p==q or lca(q) in ancestors[lca(p)][1:]


def encoding(k):
    p = [(0,1+3*i) for i in range(k)]
    q = [(0,2+3*i) for i in range(k)]
    s = [(2+3*i,3+3*i) for i in range(k)]
    guards = [((i,0),(i,1),s[i],p[i],i,None) for i in range(k)]
    arcs = [((i,1),(j,0),p[i],q[j],i,j) for i in range(k) for j in range(k) if i!=j]
    return guards,arcs


def verify_encodings():
    checked = 0
    for k in range(1,5):
        guards,arcs = encoding(k)
        vertices = list(product(range(k),range(2)))
        for subset in subsets(guards+arcs):
            es = [(x[0],x[1]) for x in subset]
            extension = order(vertices,es)
            # Independent condition: a cycle in the subdigraph induced by guarded vertices.
            guarded = {x[4] for x in subset if x[5] is None}
            projected = [(x[4],x[5]) for x in subset if x[4] in guarded and x[5] in guarded]
            assert (extension is None)==(order(guarded,projected) is None)
            if extension is not None:
                seq=[0]
                for i,b in extension:
                    if b==0: seq.extend([3+3*i,2+3*i])
                    else: seq.append(1+3*i)
                real=signature(seq[::-1])
                assert all(real(x[2],x[3]) for x in subset)
            checked+=1
        # Independent exact optimization by enumerating all orders of 2k tokens.
        # For fixed input arcs, all forward guards and forward arcs can be taken.
        if k <= 3:
            for graph in subsets(arcs):
                observations=guards+list(graph)
                def score(seq):
                    pos={v:j for j,v in enumerate(seq)}
                    return sum(pos[x[0]]<pos[x[1]] for x in observations)
                best=max(map(score,permutations(vertices)))
                fvs=min(len(drop) for drop in subsets(list(range(k)))
                    if order(range(k),[(r[4],r[5]) for r in graph if r[4] not in drop and r[5] not in drop]) is not None)
                assert best+fvs==len(observations)
    return checked


def verify_rounding():
    rng=Random(61026)
    tests=0
    for n in range(1,7):
        pairs=list(combinations_with_replacement(range(n),2))
        constraints=list(product(pairs,repeat=2))
        observed={edge:0 for edge in constraints}
        for seq in permutations(range(n)):
            real=signature(seq)
            pos={x:i for i,x in enumerate(seq)}
            for left,right in constraints:
                val=real(left,right)
                assert val==fits(left,right,pos)
                check=event(left,right)
                if isinstance(check,tuple):
                    support,good=check
                    check=min(support,key=pos.get) in good
                assert check==val
                observed[left,right]+=val
                tests+=1
        import math
        for (l,r), hits in observed.items():
            assert 3*hits>=math.factorial(n) or (r[0]==r[1] and l!=r)
        for trial in range(60):
            rows=[[*l,*r,rng.randrange(1,101)] for l,r in rng.sample(constraints,rng.randrange(len(constraints)+1))]
            seq,retained=approximate(n,rows)
            real=signature(seq)
            assert all(real(l,r) for l,r,w in retained)
            eligible=sum(w for a,b,c,d,w in rows if (a,b)==(c,d) or c!=d)
            assert 3*sum(w for l,r,w in retained)>=eligible
    return tests


if __name__=='__main__':
    print(verify_encodings(),'guard/arc subsets')
    print(verify_rounding(), 'direct tree comparisons and weighted relation checks passed')
