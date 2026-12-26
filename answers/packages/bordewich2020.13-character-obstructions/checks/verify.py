"""Independent finite checks for state factors, partial-profile compression and lobsters."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,product
from random import Random


def partitions(items):
    if not items:
        yield ()
        return
    x,*rest=items
    for part in partitions(rest):
        yield ((x,),)+part
        for j,block in enumerate(part):
            yield part[:j]+((x,)+block,)+part[j+1:]


def graph(edges):
    adj=defaultdict(set)
    for u,v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


class Hulls:
    def __init__(self,edges):
        adj=graph(edges)
        index={v:i for i,v in enumerate(adj)}
        self.path={}
        for source in adj:
            todo=[(source,None,1<<index[source])]
            while todo:
                v,prev,mask=todo.pop()
                self.path[source,v]=mask
                for u in adj[v]-{prev}:
                    todo.append((u,v,mask | (1<<index[u])))
        self.hull=lru_cache(None)(self._hull)

    def _hull(self,state):
        result=0
        for y in state:
            result |= self.path[state[0],y]
        return result

    def displays(self,part):
        occupied=0
        for state in part:
            h=self.hull(tuple(sorted(state)))
            if h&occupied:
                return False
            occupied |= h
        return True


def trees(n):
    def extend(x,edges):
        if x==n:
            yield edges
            return
        z=n+x-2
        for j,(u,v) in enumerate(edges):
            yield from extend(x+1,edges[:j]+edges[j+1:]+[(u,z),(v,z),(x,z)])
    yield from extend(3,[(0,n),(1,n),(2,n)])


def canonical(part):
    return tuple(sorted(tuple(sorted(block)) for block in part))


def factors(part):
    # Binary state bipartitions, enumerated once by omitting the last state.
    for mask in range(1,1<<(len(part)-1)):
        yield canonical([tuple(x for i,b in enumerate(part) if mask>>i&1 for x in b),
                         tuple(x for i,b in enumerate(part) if not (mask>>i&1) for x in b)])


def factor_sets(part):
    """Actual state-tree edge factors via deletion of Prüfer leaves."""
    s=len(part)
    if s==1:
        yield ()
        return
    for code in product(range(s),repeat=max(0,s-2)):
        remaining=set(range(s))
        edges=[]
        for j,v in enumerate(code):
            u=min(remaining-set(code[j:]))
            edges.append((u,v))
            remaining.remove(u)
        edges.append(tuple(remaining))
        adj=graph(edges)
        entry=[]
        for u,v in edges:
            side=set()
            todo=[u]
            while todo:
                z=todo.pop()
                if z not in side:
                    side.add(z)
                    todo.extend(adj[z]-{v})
            entry.append(canonical([sum((part[j] for j in side),()),
                                    sum((part[j] for j in set(range(s))-side),())]))
        yield entry


def intersection(masks,full):
    answer=full
    for mask in masks:
        answer &= mask
    return answer


def factor_checks(count):
    n=5
    all_trees=[Hulls(edges) for edges in trees(n)]
    full=(1<<len(all_trees))-1
    chars=[canonical(p) for p in partitions(list(range(n)))]
    support={c:sum((1<<i) for i,t in enumerate(all_trees) if t.displays(c)) for c in chars}
    for c in chars:
        factored=0
        for resolution in factor_sets(c):
            factored |= intersection([support[b] for b in resolution],full)
        assert factored==support[c]
        count['state-tree equivalences']+=len(all_trees)
    rng=Random(28)
    for _ in range(240):
        preferred=rng.randrange(len(all_trees))
        eligible=[c for c in chars if len(c)<=3 and support[c]>>preferred&1]
        low=rng.sample(eligible,rng.randrange(len(eligible)+1))
        high=rng.sample([c for c in chars if len(c)>=4],rng.randrange(1,5))
        all_factors={b for c in high for b in factors(c)}
        base=intersection([support[c] for c in low],full)
        keep=set()
        for b in all_factors:
            if base & support[b]:
                continue
            small=next(ls for k in [1,2] for ls in combinations(low,k)
                       if intersection([support[c] for c in ls],support[b])==0)
            keep.update(small)
        assert len(keep)<=2*len(all_factors)
        reduced=intersection([support[c] for c in keep],full)
        for k in range(len(high)+1):
            for J in combinations(high,k):
                possible=intersection([support[c] for c in J],full)
                assert bool(possible&base)==bool(possible&reduced)
                count['compression subfamilies']+=1


def lobster(n,mode,i=None):
    first='b' if mode=='B' else 'a'
    last='a' if mode=='A' else 'b'
    spine=[first+'1']
    edges=[]
    for j in range(1,n):
        if j==i:
            spine.extend(['left','right'])
            edges.extend([('left',('b' if i%2 else 'a')+str(i)),
                          ('right',('a' if i%2 else 'b')+str(i+1))])
            continue
        u,v='u'+str(j),'v'+str(j)
        spine.append(u)
        use_a=(j%2==0) if mode=='A' or (mode=='H' and j<i) else (j%2==1)
        side='a' if use_a else 'b'
        edges.extend([(u,v),(v,side+str(j)),(v,side+str(j+1))])
    spine.append(last+str(n))
    edges.extend(zip(spine,spine[1:]))
    return Hulls(edges)


def lobster_checks(count):
    for n in [8,10,12]:
        taxa=[c+str(j) for j in range(1,n+1) for c in 'ab']
        A,B=lobster(n,'A'),lobster(n,'B')
        for i in range(4,n-3):
            H=lobster(n,'H',i)
            P=('a'+str(i),'a'+str(i+1))
            Q=('b'+str(i),'b'+str(i+1))
            distinguishing=0
            for q in combinations(taxa,4):
                for y in q[1:]:
                    part=canonical([(q[0],y),set(q)-{q[0],y}])
                    if A.displays(part) and B.displays(part) and not H.displays(part):
                        assert part==canonical([P,Q])
                        distinguishing+=1
                count['quartet-support comparisons']+=1
            assert distinguishing==1
            blocks=[('a1',),('a'+str(i-1),),('b'+str(i-1),),P,Q,
                    ('a'+str(i+2),),('b'+str(i+2),),('a'+str(n),)]
            smallest=9
            for partition in partitions(list(range(8))):
                count['local partitions']+=1
                if any(3 in b and 4 in b for b in partition):
                    continue
                rows=[sum((blocks[j] for j in b),()) for b in partition]
                if A.displays(rows) and B.displays(rows):
                    smallest=min(smallest,len(rows))
            assert smallest==8
            blocks[0]=tuple(c+str(j) for j in range(1,i-1) for c in 'ab')
            blocks[-1]=tuple(c+str(j) for j in range(i+3,n+1) for c in 'ab')
            assert A.displays(blocks) and B.displays(blocks) and not H.displays(blocks)


if __name__=='__main__':
    count=Counter()
    factor_checks(count)
    lobster_checks(count)
    print(dict(count))
