"""An exact maximum-weight level-1 trinet solver on a supplied tree decomposition.

Networks are canonical ordinary terms from networks.py. The DP states use ordered fork
children and ordered gall sides. A gall's bottom may be absent in a state.
"""
from functools import cache
from itertools import product

from networks import fork as ordinary_fork, gall as ordinary_gall, subsets, tip


def fork(a, b):
    return (1, a, b) if a is not None and b is not None else a or b


def gall(bottom, left, right):
    left = tuple(n for n in left if n is not None)
    right = tuple(n for n in right if n is not None)
    children = ((bottom,) if bottom is not None else ()) + left + right
    if len(children) < 2:
        return next(iter(children), None)
    return (2, bottom, left, right)


def children(term):
    if term is None or term[0] == 0:
        return ()
    if term[0] == 1:
        return term[1:]
    return ((term[1],) if term[1] is not None else ()) + term[2] + term[3]


@cache
def labels(term):
    if term and term[0] == 0:
        return frozenset([term[1]])
    return frozenset().union(*(labels(c) for c in children(term)))


def map_children(term, fn):
    if term[0] == 1:
        return fork(fn(term[1]), fn(term[2]))
    bottom = fn(term[1]) if term[1] is not None else None
    return gall(bottom, (fn(c) for c in term[2]), (fn(c) for c in term[3]))


@cache
def trace(term, keep):
    if term is None or not labels(term) & keep:
        return None
    if labels(term) <= keep:
        return term
    return map_children(term, lambda c: trace(c, keep))


@cache
def decode(term):
    if term is None or term[0] == 0:
        return term
    if term[0] == 1:
        return ordinary_fork(decode(term[1]), decode(term[2]))
    return ordinary_gall(decode(term[1]), (decode(c) for c in term[2]),
                         (decode(c) for c in term[3]))


@cache
def sequences(taxa):
    if not taxa:
        return ((),)
    return tuple((n,) + rem for s in subsets(taxa) for n in states(s)
                 for rem in sequences(taxa-s))


@cache
def states(taxa):
    if len(taxa) < 2:
        return (tip(next(iter(taxa))),) if taxa else (None,)
    result = []
    for s in subsets(taxa):
        if s == taxa:
            continue
        rem = taxa - s
        for a, b in product(states(s), states(rem)):
            result.append(fork(a, b))
        for a, side in product(states(s), sequences(rem)):
            for k in range(len(side)+1):
                result.append(gall(a, side[:k], side[k:]))
            ordered = (a,) + side
            for k in range(len(ordered)+1):
                result.append(gall(None, ordered[:k], ordered[k:]))
    return tuple(result)


def amalgamate(a, b):
    """Return a decorated term restricting exactly to both arguments."""
    common = labels(a) & labels(b)
    if trace(a, common) != trace(b, common):
        raise ValueError('decorated separator traces differ')
    if not common:
        return fork(a, b)
    for node, other in ((a, b), (b, a)):
        active = [c for c in children(node) if labels(c) & common]
        if len(active) == 1:
            return map_children(node, lambda c: amalgamate(c, other) if c == active[0] else c)
    if a[0] == 0:
        return a
    if a[0] == 1:
        return fork(amalgamate(a[1], b[1]), amalgamate(a[2], b[2]))

    def merge_side(xs, ys):
        i = j = 0
        merged = []
        while i < len(xs) or j < len(ys):
            if i < len(xs) and not labels(xs[i]) & common:
                merged.append(xs[i])
                i += 1
            elif j < len(ys) and not labels(ys[j]) & common:
                merged.append(ys[j])
                j += 1
            else:
                merged.append(amalgamate(xs[i], ys[j]))
                i += 1
                j += 1
        return merged

    return gall(amalgamate(a[1], b[1]), merge_side(a[2], b[2]), merge_side(a[3], b[3]))


def maximize(bags, parents, constraints):
    """Rooted bags in parent-first order. Return integer weight and an ordinary witness."""
    bags = [frozenset(b) for b in bags]
    if not bags or len(bags) != len(parents) or parents[0] is not None:
        raise ValueError('expected a nonempty rooted bag tree')
    seen = set(bags[0])
    kids = [[] for _ in bags]
    for i in range(1, len(bags)):
        p = parents[i]
        if not 0 <= p < i or not (seen & bags[i]) <= bags[p]:
            raise ValueError('the parent or the running-intersection condition is invalid')
        kids[p].append(i)
        seen.update(bags[i])
    assigned = [[] for _ in bags]
    for net, weight in constraints:
        domain = labels(net)
        owner = next((i for i, bag in enumerate(bags) if domain <= bag), None)
        if owner is None:
            raise ValueError('constraint has no containing bag')
        assigned[owner].append((domain, net, weight))
    best = [{} for _ in bags]
    for i in reversed(range(len(bags))):
        boundary = bags[i] & bags[parents[i]] if i else frozenset()
        for state in states(bags[i]):
            value = sum(weight for domain, net, weight in assigned[i]
                        if decode(trace(state, domain)) == net)
            for child in kids[i]:
                value += best[child][trace(state, bags[child])][0]
            key = trace(state, boundary)
            if key not in best[i] or best[i][key][0] < value:
                best[i][key] = (value, state)
    selected = [None] * len(bags)
    selected[0] = best[0][None][1]
    for i, state in enumerate(selected):
        for child in kids[i]:
            separator = trace(state, bags[child])
            selected[child] = best[child][separator][1]

    witnesses = selected.copy()
    for i in reversed(range(len(bags))):
        for child in kids[i]:
            witnesses[i] = amalgamate(witnesses[i], witnesses[child])
    return best[0][None][0], decode(witnesses[0])
