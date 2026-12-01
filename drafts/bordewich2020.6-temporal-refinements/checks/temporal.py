"""Refinement search with a small exact cherry-picking oracle. Rows are cluster families."""
from functools import lru_cache
from itertools import combinations, product


def restrict(taxa,profile,x):
    small=taxa-{x}
    return frozenset(frozenset(d for c in row if 1<len(d:=c-{x})<len(small)) for row in profile)


def siblings(taxa,row,x):
    return {y for y in taxa-{x} if all((x in c)==(y in c) for c in row)}


@lru_cache(None)
def picking(taxa,profile,k,binary):
    """Exhaust over pickable leaves and minimum sibling covers, returning moves in order."""
    if len(taxa)==1:
        return ()
    for x in sorted(taxa):
        options=[siblings(taxa,t,x) for t in profile]
        if not all(options):
            continue
        max_size=min(len(taxa)-1,k+1,2 if binary else len(taxa))
        for d in range(1,max_size+1):
            covers=[s for s in combinations(sorted(taxa-{x}),d) if all(a.intersection(s) for a in options)]
            if not covers:
                continue
            tail=picking(taxa-{x},restrict(taxa,profile,x),k+1-d,binary)
            if tail is not None:
                return ((x,covers[0]),)+tail
            break
    return None


def build_network(taxa,moves):
    """Invert a picking sequence, co-timing the donors at each insertion."""
    root=next(iter(taxa-{x for x,donors in moves}))
    arcs=set()
    nxt=max(taxa)+1
    times={}
    for stage,(x,donors) in enumerate(reversed(moves),1):
        points=[]
        for y in donors:
            q=nxt
            nxt+=1
            times[q]=stage
            if root==y:
                root=q
            else:
                parent=next(p for p,v in arcs if v==y)
                arcs.remove((parent,y))
                arcs.add((parent,q))
            arcs.add((q,y))
            points.append(q)
        if len(points)==1:
            arcs.add((points[0],x))
        else:
            r=nxt
            nxt+=1
            times[r]=stage
            arcs.update((q,r) for q in points)
            arcs.add((r,x))
    times.update((x,len(moves)+1) for x in taxa)
    return root,times,arcs


def joins(parts):
    """All rooted binary resolutions of distinguishable child clades."""
    if len(parts)==1:
        yield frozenset()
        return
    for m in range(len(parts)-1):
        for others in combinations(range(1,len(parts)),m):
            chosen={0,*others}
            a=[p for i,p in enumerate(parts) if i in chosen]
            b=[p for i,p in enumerate(parts) if i not in chosen]
            split={frozenset().union(*g) for g in (a,b) if len(g)>1}
            for left,right in product(joins(a),joins(b)):
                yield frozenset(split)|left|right


def children(taxa,row):
    all_sets=set(row)|{taxa}|{frozenset((x,)) for x in taxa}
    return {c:tuple(d for d in all_sets if d<c and not any(d<e<c for e in all_sets)) for c in all_sets}


def refinements(taxa,row):
    top=children(taxa,row)
    lists=[list(joins(parts)) for parts in top.values() if len(parts)>2]
    return frozenset(row.union(*s) for s in product(*lists))


def profile_statistics(taxa,row):
    top=children(taxa,row)
    def height(c):
        return int(len(top[c])>2)+max((height(d) for d in top[c]),default=0)
    return sum(bool(p) and all(len(d)==1 for d in p) for p in top.values()),height(taxa),max(map(len,top.values()))


def search(taxa,profile,k,binary):
    """Return a temporal network, or None. Use enumeration for the binary-profile oracle."""
    reduced=frozenset(t for t in profile if not any(t<u for u in profile))
    moves=[]
    remaining=taxa
    while len(remaining)>1:
        pair=next(((x,y) for x,y in combinations(sorted(remaining),2)
                   if all(y in siblings(remaining,t,x) for t in reduced)),None)
        if pair is None:
            break
        x,y=pair
        reduced=restrict(remaining,reduced,x)
        remaining-= {x}
        moves.append((x,(y,)))
    if len(remaining)==1:
        return build_network(taxa,tuple(moves))
    if any(profile_statistics(remaining,t)[0]>2*k for t in reduced):
        return None
    lists=[refinements(remaining,t) for t in reduced]
    @lru_cache(None)
    def branch(chosen):
        if chosen:
            seq=picking(remaining,chosen,k,binary)
            if seq is None:
                return None
        unmet=next((options for options in lists if not options.intersection(chosen)),None)
        if unmet is None:
            return tuple(moves)+seq
        if len(chosen)==2**k:
            return None
        for t in unmet:
            result=branch(chosen|{t})
            if result is not None:
                return result
        return None
    seq=branch(frozenset())
    return None if seq is None else build_network(taxa,seq)
