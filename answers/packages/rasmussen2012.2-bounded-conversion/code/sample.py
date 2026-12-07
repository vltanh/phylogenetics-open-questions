"""Rational sampling of ordered histories with a certified Poisson cutoff."""
from fractions import Fraction as F
from math import lcm

from bridge import apply, boundary, probability, states, uniformization


def weights_for_cutoff(z,tolerance):
    weights=[F(1)]
    total=F(1)
    j=0
    while True:
        following=weights[-1]*z/(j+1)
        if z<j+2 and following/(1-z/(j+2))<=tolerance*total:
            return weights
        weights.append(following)
        total+=following
        j+=1


def choose(items,weights,rng):
    scale=lcm(*(x.denominator for x in weights))
    counts=[x.numerator*(scale//x.denominator) for x in weights]
    draw=rng.randrange(sum(counts))
    for item,count in zip(items,counts,strict=True):
        if draw<count:
            return item
        draw-=count
    raise AssertionError("unreachable exhaustive sampling state")


def bridge_tables(initial,epochs,tolerance):
    lower,_=probability(initial,epochs,tolerance/4)
    if lower<=0:
        raise ValueError("cannot certify a positive acceptance probability at this tolerance")
    k=sum(initial)
    older_d=1+max(epochs[-1].destination)
    older={x:F(1) for x in states(older_d,k)}
    tables=[]
    for epoch in reversed(epochs):
        all_states=states(len(epoch.per_pair),k)
        index={s:i for i,s in enumerate(all_states)}
        weight,rows=uniformization(epoch,k,all_states,index)
        poisson=weights_for_cutoff(weight*epoch.duration,tolerance*lower/len(epochs))
        powers=[[older.get(boundary(epoch,a,older_d),F(0)) for a in all_states]]
        for _ in poisson[1:]:
            powers.append(apply(rows,powers[-1]))
        normalizer=sum(poisson)
        older={s:sum(w*h[i] for w,h in zip(poisson,powers,strict=True))/normalizer
               for i,s in enumerate(all_states)}
        tables.append((epoch,all_states,index,poisson,rows,powers,older_d))
        older_d=len(epoch.per_pair)
    return tables[::-1]


def sample(initial,epochs,rng,tolerance=F(1,10**6)):
    """Sample the ordered, labeled history conditional on bounded virtual counts.

    Event times within each interval are omitted. The output keeps virtual event
    counts and genuine slot indices, so times can be filled by uniform order
    statistics. The history law has total variation error at most tolerance.
    """
    # The cutoff must retain positive accepted mass even at a coarse tolerance.
    tables=bridge_tables(initial,epochs,min(tolerance,F(1,2)))
    samples=iter(range(sum(initial)))
    groups=[[frozenset((next(samples),)) for _ in range(a)] for a in initial]
    result=[]
    for epoch,space,index,z,rows,powers,older_d in tables:
        now=index[tuple(map(len,groups))]
        j=choose(range(len(z)),[w*h[now] for w,h in zip(z,powers,strict=True)],rng)
        event=[]
        for slot in range(1,j+1):
            candidates=rows[now]
            following=choose([i for i,_ in candidates],
                             [v*powers[j-slot][i] for i,v in candidates],rng)
            if now==following:
                continue
            before,after=space[now],space[following]
            source,= [i for i in range(len(groups)) if after[i]<before[i]]
            destinations=[i for i in range(len(groups)) if after[i]>before[i]]
            if destinations:
                dest,=destinations
                line=groups[source].pop(rng.randrange(len(groups[source])))
                groups[dest].append(line)
                event.append((slot,"migration",source,dest,tuple(sorted(line))))
            else:
                a,b=sorted(rng.sample(range(len(groups[source])),2),reverse=True)
                one,two=groups[source].pop(a),groups[source].pop(b)
                groups[source].append(one|two)
                event.append((slot,"coalescence",source,tuple(sorted(one)),tuple(sorted(two))))
            now=following
        counts=tuple(map(len,groups))
        mapped=boundary(epoch,counts,older_d)
        assert mapped is not None
        merged=[[] for _ in range(older_d)]
        for dest,a in zip(epoch.destination,groups,strict=True):
            merged[dest].extend(a)
        assert tuple(map(len,merged))==mapped
        groups=merged
        result.append((j,tuple(event),counts))
    return result,groups
