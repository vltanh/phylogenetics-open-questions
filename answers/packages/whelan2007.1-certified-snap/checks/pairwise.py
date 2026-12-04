"""Exact distance and pair bounds for stationary equal-input substitution."""

from fractions import Fraction as F
from itertools import combinations
from math import prod

from snap_search import geometry, parity


def pair_intervals(tree, n, pendant, internal):
    """Exact path fidelities for independent resolving lengths in a common interval."""
    cuts, unresolved = geometry(tree)
    lower, upper = internal
    by_pair = {}
    for i,j in combinations(range(n),2):
        marks = (1 << i) | (1 << j)
        old = sum((marks & cut).bit_count() % 2 for cut in cuts)
        extra = sum(parity(arms,marks) for arms in unresolved)
        ends = pendant[i]*pendant[j]
        by_pair[i,j] = ends*lower**(old+extra), ends*upper**old
    return by_pair


def site_upper(intervals, stationary, messages, weights):
    """A soft-evidence intersection bound from pairwise failure moments."""
    fail = tuple(tuple(1-r for r in m) for m in messages)
    mean = tuple(sum(p*x for p,x in zip(stationary,row)) for row in fail)
    pair_upper = {}
    for (i,j),(lo,hi) in intervals.items():
        baseline = mean[i]*mean[j]
        slope = sum(p*a*b for p,a,b in zip(stationary,fail[i],fail[j]))-baseline
        pair_upper[i,j] = baseline + slope*(hi if slope >= 0 else lo)
    cap = min(1-a for a in mean)
    cap = min(cap, *(1-mean[i]-mean[j]+b for (i,j),b in pair_upper.items()))
    for weight in weights:
        first = sum(w*a for w,a in zip(weight,mean))
        second = sum(w*w*a for w,a in zip(weight,mean))
        second += 2*sum(weight[i]*weight[j]*b for (i,j),b in pair_upper.items())
        if second > 0:
            cap = min(cap,1-first*first/second)
    return cap


def exact_site(tree, stationary, messages, pendant, active):
    """Direct pruning, independent of Fourier or Pareto computation."""
    def advance(v, fidelity):
        mean = sum(p*x for p,x in zip(stationary,v))
        return tuple(fidelity*x+(1-fidelity)*mean for x in v)

    def node(t):
        if isinstance(t,int):
            return advance(messages[t],pendant[t])
        vector = tuple(prod(x) for x in zip(*(node(c) for c in t)))
        return advance(vector,active)

    tip = node(0)
    return sum(p*prod(x) for p,x in zip(stationary,zip(tip,*(node(child) for child in tree))))


def split_caps(tree, stationary, messages, pendant, lower, upper):
    n = len(messages)
    pair_caps = pair_intervals(tree,n,pendant,(lower,upper))
    weights = [(1,)*n]
    weights.extend(tuple(F(2) if i==j else F(1) for i in range(n)) for j in range(n))
    return site_upper(pair_caps,stationary,messages,weights)
