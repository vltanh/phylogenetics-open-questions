"""Two independent checks of the five-taxon obstruction and its replication."""
from functools import cache
from itertools import combinations, permutations, product

def blocks(items):
    if not items:
        yield ()
        return
    x,*rest=items
    for p in blocks(rest):
        yield ((x,),)+p
        for i,group in enumerate(p):
            yield p[:i]+((x,)+group,)+p[i+1:]

def chain(branches, base=None):
    for item in reversed(branches):
        base=item if base is None else (item,base)
    return base

def induced(tree, chosen):
    if isinstance(tree,int):
        return tree if tree in chosen else None
    left,right=(induced(t,chosen) for t in tree)
    return right if left is None else left if right is None else (left,right)

def outside(tree,three):
    left,right=induced(tree,three)
    return left if isinstance(left,int) else right

@cache
def templates(m):
    """Distinct displayed masks at the root blob with m pendant components."""
    if m==2:
        return ((),)
    triples=list(combinations(range(m),3))
    rows=set()
    for bot,*upper in permutations(range(m)):
        for k in range(m):
            a,b=upper[:k],upper[k:]
            first=(chain(a,bot),chain(b)) if b else chain(a,bot)
            second=(chain(a),chain(b,bot)) if a else chain(b,bot)
            rows.add(tuple(1<<outside(first,t) | 1<<outside(second,t) for t in triples))
    return tuple(rows)

@cache
def masks(n):
    """Every level-one display profile, deduplicated by its triplets."""
    if n<=2:
        return (0,)
    labels=tuple(range(n))
    triples=list(combinations(labels,3))
    result=set()
    for partition in blocks(labels):
        m=len(partition)
        if m<2:
            continue
        part={x:i for i,block in enumerate(partition) for x in block}
        keys=list(combinations(range(m),3))
        inner=[]
        for block in partition:
            positions=[triples.index(t) for t in combinations(block,3)]
            inner.append([sum(((v>>(3*j))&7)<<(3*i) for j,i in enumerate(positions))
                          for v in masks(len(block))])
        for template in templates(m):
            base=0
            for pos,t in enumerate(triples):
                who=tuple(part[x] for x in t)
                if len(set(who))==1:
                    continue
                if len(set(who))==2:
                    mask=1<<next(i for i,y in enumerate(who) if who.count(y)==1)
                else:
                    row=template[keys.index(tuple(sorted(who)))]
                    mask=sum(1<<i for i,y in enumerate(who) if row>>y&1)
                base|=mask<<(3*pos)
            result.update(base|sum(children) for children in product(*inner))
    return tuple(sorted(result))

def five_table(bad):
    labels=range(5)
    groups=(0,0,1,1,2)
    table={}
    for t in combinations(labels,3):
        g=[groups[x] for x in t]
        if len(set(g))==2:
            table[t]=next(x for x in t if g.count(groups[x])==1)
        else:
            table[t]=4 if bad and t==(0,2,4) else 3 if t==(1,3,4) else t[0]
    return table

def sn_sets(table):
    labels=sorted({x for t in table for x in t})
    return {frozenset(b) for r in range(2,len(labels)) for b in combinations(labels,r)
            if all(out not in b for t,out in table.items() if len(set(t)&set(b))==2)}

def verify():
    profiles=masks(5)
    for bad in (False,True):
        table=five_table(bad)
        mask=sum(1<<(3*i+t.index(table[t])) for i,t in enumerate(sorted(table)))
        feasible=any(v&mask==mask for v in profiles)
        assert feasible != bad
        assert sn_sets(table)=={frozenset({0,1}),frozenset({2,3})}
    total=0
    for sizes in product(range(1,5), repeat=3):
        a,b,c=sizes
        a_star,b_star=a,a+b+1
        parts=[tuple(range(a+1)),tuple(range(a+1,a+b+2)),tuple(range(a+b+2,a+b+c+2))]
        for x,y,z in product(parts[0][:-1],parts[1][:-1],parts[2]):
            rename=dict(zip((x,a_star,y,b_star,z),range(5)))
            for t in combinations(sorted(rename),3):
                g=[next(i for i,p in enumerate(parts) if u in p) for u in t]
                if len(set(g))==2:
                    winner=t[next(j for j,v in enumerate(g) if g.count(v)==1)]
                else:
                    winner=z if t==(x,y,z) else b_star if (a_star in t and b_star in t) else t[0]
                key=tuple(sorted(rename[v] for v in t))
                assert rename[winner]==five_table(True)[key]
            total+=1
    print(f'{len(profiles)} distinct display profiles at five leaves, both SN-set enumerations, and {total} planted defects checked')

if __name__=='__main__':
    verify()
