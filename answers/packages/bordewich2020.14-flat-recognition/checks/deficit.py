"""Exact recognition by extending one neighboring tope at a time."""
from functools import cache
from itertools import combinations


def recognize_by_deficit(n, sides):
    full=(1<<n)-1
    def canon(side):
        return min(side,full^side)
    goal=n*(n-1)//2
    quads=[sum(1<<x for x in q) for q in combinations(range(n),4)]
    @cache
    def complete(s):
        if len(s)>goal:
            return None
        for q in quads:
            observed={min(a&q,(full^a)&q) for a in s}-{0}
            if len(observed)>6 or (len(s)==goal and len(observed)!=6):
                return None
        if len(s)==goal:
            return s
        frontier={canon(a^(1<<x)) for a in s|{0} for x in range(n)}-{0}-s
        for extra in sorted(frontier):
            witness=complete(s|{extra})
            if witness is not None:
                return witness
        return None
    return complete(frozenset(map(canon,sides)))
