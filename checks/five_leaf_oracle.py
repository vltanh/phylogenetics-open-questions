"""Exact gall display masks. Adapted from the standalone jansson2006-level1.1 checker."""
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
