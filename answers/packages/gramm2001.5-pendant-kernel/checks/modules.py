"""Exact pendant-module recognition and unweighted reduction for complete quartet inputs.

Tables map each sorted four-tuple to either pair of the displayed bipartition.
"""
from itertools import combinations


def partner(data, quartet, x):
    q = tuple(sorted(quartet))
    side = set(data[q])
    return next(iter((side if x in side else set(q)-side)-{x}))


def labels(t):
    return {t} if isinstance(t,int) else labels(t[0]) | labels(t[1])


def outgroup(t, triple):
    query=set(triple)
    while not isinstance(t,int):
        keep=query & labels(t[0])
        if len(keep)==1:
            return next(iter(keep))
        if len(keep)==2:
            return next(iter(query-keep))
        t=t[0] if keep else t[1]
    raise ValueError('malformed rooted triple')


def displayed(t,q):
    for a,b in combinations(q,2):
        rest=set(q)-{a,b}
        if all(outgroup(t,[a,b,y])==y for y in rest):
            return min(tuple(sorted((a,b))),tuple(sorted(rest)))
    raise ValueError('no resolved quartet')


def rooted_shape(M,o,data):
    clades={frozenset([x]) for x in M} | {frozenset(M)}
    for a,b in combinations(M,2):
        clades.add(frozenset({a,b}|{x for x in M-{a,b} if partner(data,(a,b,x,o),a)!=b}))
    if any(A&B and not (A<=B or B<=A) for A,B in combinations(clades,2)):
        return None
    def create(A):
        if len(A)==1:
            return next(iter(A))
        parts=[B for B in clades if B<A and not any(B<C<A for C in clades)]
        if len(parts)!=2:
            raise ValueError
        parts.sort(key=min)
        return create(parts[0]),create(parts[1])
    try:
        return create(frozenset(M))
    except ValueError:
        return None


def certify(M,V,data):
    M,V=set(M),set(V)
    X=V-M
    if len(M)<2 or not X or not M<=V:
        return None
    R=rooted_shape(M,min(X),data)
    if R is None:
        return None
    fixed={}
    for q in combinations(sorted(V),4):
        inner=M.intersection(q)
        outer=X.intersection(q)
        if len(inner)==1:
            x,=inner
            key=tuple(sorted(outer))
            v=partner(data,q,x)
            if key in fixed and fixed[key]!=v:
                return None
            fixed[key]=v
        elif len(inner)==2:
            a,b=inner
            if partner(data,q,a)!=b:
                return None
        elif len(inner)==3:
            o,=outer
            if partner(data,q,o)!=outgroup(R,inner):
                return None
        elif len(inner)==4:
            a=q[0]
            side=set(displayed(R,q))
            expect=next(iter((side if a in side else set(q)-side)-{a}))
            if partner(data,q,a)!=expect:
                return None
    return R


def discover(V,data):
    V=set(V)
    candidates=set()
    for o in V:
        for a,b in combinations(sorted(V-{o}),2):
            M={a,b}|{x for x in V-{o,a,b} if partner(data,(a,b,x,o),a)!=b}
            candidates.add(frozenset(M))
    found={}
    for M in sorted(candidates,key=lambda x:(-len(x),sorted(x))):
        R=certify(M,V,data)
        if R is not None:
            found[M]=R
    return found


def reduce_once(V,data,k):
    V=set(V)
    for M,R in discover(V,data).items():
        if len(M)>k+1:
            kept=set(sorted(M)[:k+1])
            newV=(V-M)|kept
            return newV,{q:v for q,v in data.items() if set(q)<=newV},(M,R,kept)
    return V,data,None


def generate(labels_in):
    """All unrooted trees, rooted on the pendant edge at the least taxon."""
    V=sorted(labels_in)
    def rooted(xs):
        if len(xs)==1:
            yield xs[0]
            return
        head,*rest=xs
        for count in range(len(rest)):
            for left in combinations(rest,count):
                for a in rooted([head,*left]):
                    for b in rooted(sorted(set(rest)-set(left))):
                        yield a,b
    if len(V)==1:
        yield V[0]
    else:
        for t in rooted(V[1:]):
            yield V[0],t


def minimum(V,data):
    return min(sum(partner(data,q,q[0])!=partner({q:displayed(t,q)},q,q[0]) for q in data)
               for t in generate(V))


def restricted_value(M,V,data):
    x=min(M)
    W=set(V)-set(M)|{x}
    def value(t):
        ans=0
        for q in combinations(sorted(W),4):
            loss=partner(data,q,q[0])!=partner({q:displayed(t,q)},q,q[0])
            ans+=loss*(len(M) if x in q else 1)
        return ans
    return min(map(value,generate(W)))

def quotient(V,data,groups):
    """Build a weighted quartet quotient of already certified disjoint groups."""
    V=set(V)
    group_list=[frozenset(g) for g in groups]
    taken=set()
    for g in group_list:
        if not g<=V or taken.intersection(g) or certify(g,V,data) is None:
            raise ValueError('expected certified disjoint groups')
        taken.update(g)
    group_list += [frozenset([x]) for x in sorted(V-taken)]
    rep={min(g):g for g in group_list}
    weights={}
    observations={}
    for q in combinations(sorted(rep),4):
        prod=1
        for x in q:
            prod*=len(rep[x])
        weights[q]=prod
        observations[q]=data[q]
    return rep,observations,weights


def weighted_minimum(rep,observations,weights):
    def value(t):
        return sum(weights[q] for q in observations if partner(observations,q,q[0])!=
                   partner({q:displayed(t,q)},q,q[0]))
    return min(map(value,generate(rep)))
