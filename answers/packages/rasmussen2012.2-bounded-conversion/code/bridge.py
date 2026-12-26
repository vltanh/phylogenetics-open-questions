"""Certified count-state bridge probabilities for a scheduled coalescent."""
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import comb


F = Fraction


@dataclass(frozen=True)
class Epoch:
    duration: Fraction
    per_pair: tuple
    migration: tuple
    destination: tuple
    founder_limits: tuple

    def check(self):
        d = len(self.per_pair)
        if d == 0 or len(self.destination) != d or len(self.founder_limits) != d:
            raise ValueError("all boundary arrays must match the number of active loci")
        if len(self.migration) != d or any(len(row)!=d for row in self.migration):
            raise ValueError("migration rates must form a square matrix")
        if self.duration<0 or any(c<0 for c in self.per_pair):
            raise ValueError("durations and rates must be nonnegative")
        if any(self.migration[i][i]!=0 or any(m<0 for m in row)
               for i,row in enumerate(self.migration)):
            raise ValueError("migration rates must be nonnegative with a zero diagonal")
        if any(x is not None and x<0 for x in self.founder_limits):
            raise ValueError("founder capacities must be nonnegative integers")


@cache
def states(d, k):
    """All d-dimensional count vectors with sum at most k."""
    if d == 0:
        return ((),)
    return tuple((a, *rest) for a in range(k+1) for rest in states(d-1,k-a))


def uniformization(epoch,k,state_space,index):
    """Sparse stochastic rows, or the identity when the rate bound is zero."""
    d = len(epoch.per_pair)
    limit = comb(k,2)*max(epoch.per_pair) + k*max(map(sum,epoch.migration))
    if limit == 0:
        return limit,[((i,F(1)),) for i in range(len(state_space))]
    rows = []
    for i,counts in enumerate(state_space):
        row = []
        total = F(0)
        for a,number in enumerate(counts):
            if number == 0:
                continue
            next_counts = list(counts)
            next_counts[a] -= 1
            rate = comb(number,2)*epoch.per_pair[a]
            if rate:
                row.append((index[tuple(next_counts)],rate/limit))
                total += rate
            for b,migration in enumerate(epoch.migration[a]):
                if migration:
                    next_counts[b] += 1
                    rate = number*migration
                    row.append((index[tuple(next_counts)],rate/limit))
                    total += rate
                    next_counts[b] -= 1
        row.append((i,1-total/limit))
        rows.append(tuple(row))
    return limit, rows


def apply(rows,vector):
    return [sum(p*vector[j] for j,p in row) for row in rows]


def propagate(rows,z,prior_low,prior_high,tolerance):
    """Action of the CTMC exponential with certified rational enclosures."""
    lo,hi = list(prior_low),list(prior_high)
    out_lo,out_hi = lo.copy(),hi.copy()
    j = 0
    mass = weight = F(1)
    while True:
        first_missing = weight*z/(j+1)
        if z < j+2:
            tail = first_missing/(1-z/(j+2))
            if tail <= tolerance*mass:
                break
        j += 1
        weight = first_missing
        mass += weight
        lo,hi = apply(rows,lo),apply(rows,hi)
        out_lo = [x+weight*y for x,y in zip(out_lo,lo)]
        out_hi = [x+weight*y for x,y in zip(out_hi,hi)]
    return [x/(mass+tail) for x in out_lo],[min(F(1),(x+tail)/mass) for x in out_hi]


def boundary(epoch, counts, older_d):
    if any(bound is not None and x>bound for x,bound in zip(counts,epoch.founder_limits)):
        return None
    result = [0]*older_d
    for d,number in zip(epoch.destination,counts):
        result[d] += number
    return tuple(result)


def probability(initial,epochs,tolerance=F(1,10**10),terminal=None):
    """Enclose the probability of all deadlines and an optional oldest-state event."""
    if not epochs or tolerance<=0 or any(x<0 for x in initial):
        raise ValueError("need nonnegative initial counts, positive tolerance, and at least one epoch")
    if len(initial)!=len(epochs[0].per_pair):
        raise ValueError("initial counts do not match active loci")
    k = sum(initial)
    older_d = 1+max(epochs[-1].destination)
    terminal = (lambda _: True) if terminal is None else terminal
    older = {x:(F(1),F(1)) if terminal(x) else (F(0),F(0)) for x in states(older_d,k)}
    for epoch in reversed(epochs):
        epoch.check()
        if any(not 0<=x<older_d for x in epoch.destination):
            raise ValueError("boundary destination is not an older locus")
        d = len(epoch.per_pair)
        all_states = states(d,k)
        index = {v:i for i,v in enumerate(all_states)}
        g = [older.get(boundary(epoch,v,older_d),(F(0),F(0))) for v in all_states]
        prior_lo,prior_hi = zip(*g)
        rate,rows = uniformization(epoch,k,all_states,index)
        low,high = propagate(rows,rate*epoch.duration,prior_lo,prior_hi,tolerance/(2*len(epochs)))
        older = dict(zip(all_states,zip(low,high)))
        older_d = d
    return older[initial]


def conditional(initial,epochs,terminal,tolerance=F(1,10**10)):
    den_lo,den_hi = probability(initial,epochs,tolerance)
    if den_lo <= 0:
        raise ValueError("no certified positive probability of meeting the founder constraints")
    lo,hi = probability(initial,epochs,tolerance,terminal)
    return lo/den_hi,min(F(1),hi/den_lo)
