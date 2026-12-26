"""Solve two-sided LAPCS using viable candidates and an exact conflict-graph search.

Words use zero-based coordinates. Arcs are increasing pairs, with no multiplicity.
The default solver is simple branch-and-bound, independent of the cited FPT engine.
"""
from itertools import combinations


def lcs_table(a, b):
    t = [[0] * (len(b) + 1) for _ in range(len(a) + 1)]
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            t[i+1][j+1] = t[i][j]+1 if x == y else max(t[i+1][j], t[i][j+1])
    return t


def instance(a, b, arcs_a, arcs_b, ka, kb):
    if min(ka, kb) < 0:
        raise ValueError("deletion budgets must be nonnegative")
    length = max(0, len(a)-ka, len(b)-kb)
    prefix = lcs_table(a, b)
    suffix = lcs_table(a[::-1], b[::-1])
    if prefix[-1][-1] < length:
        return None
    pairs = [(i,j) for i,x in enumerate(a) for j,y in enumerate(b)
             if x == y and prefix[i][j] + 1 + suffix[len(a)-1-i][len(b)-1-j] >= length]
    conflicts = [set() for _ in pairs]
    for u,v in combinations(range(len(pairs)), 2):
        (i,j),(h,k) = pairs[u],pairs[v]
        if i == h or j >= k or (((i,h) in arcs_a) != ((j,k) in arcs_b)):
            conflicts[u].add(v)
            conflicts[v].add(u)
    return pairs, conflicts, length


def blocks(pairs):
    """A disjoint partition into incompatible pairs or singletons, minimizing
    the number of blocks over the two side choices of each incidence component."""
    by_left, by_right = {}, {}
    for idx, (i,j) in enumerate(pairs):
        by_left.setdefault(i, []).append(idx)
        by_right.setdefault(j, []).append(idx)
    unseen = set(range(len(pairs)))
    groups = []
    while unseen:
        root = unseen.pop()
        todo, left, right = [root], {}, {}
        while todo:
            u = todo.pop()
            i,j = pairs[u]
            for key, part, adj in ((i,left,by_left),(j,right,by_right)):
                if key in part:
                    continue
                part[key] = adj[key]
                for v in adj[key]:
                    if v in unseen:
                        unseen.remove(v)
                        todo.append(v)
        def split(part):
            return [tuple(adj[t:t+2]) for adj in part.values() for t in range(0,len(adj),2)]
        groups.extend(min((split(left),split(right)), key=len))
    return groups


def formula(pairs, conflicts, length):
    """Return ordinary two-CNF and allowed clause deletions (signed 1-based literals).
    A negative budget certifies rejection. Clause copies have separate identities."""
    parts = blocks(pairs)
    q = len(parts)-length
    if q < 0:
        return [], q
    soft = [tuple(x+1 for x in group) for group in parts]
    hard = [(-u-1,-v-1) for u,vs in enumerate(conflicts) for v in vs if u < v]
    return soft + hard*(q+1), q


def matching(adj):
    """Return a maximum matching from the left indices to their neighbors."""
    from collections import deque
    left, right = {}, {}
    for root in range(len(adj)):
        queue = deque([root])
        parent = {}
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if v in parent:
                    continue
                parent[v] = u
                if v not in right:
                    while True:
                        a = parent[v]
                        old = left.get(a)
                        left[a] = v
                        right[v] = a
                        if old is None:
                            break
                        v = old
                    queue.clear()
                    break
                queue.append(right[v])
    return left


def certificates(pairs, conflicts, length):
    """Return endpoint charges and twice the independent-set LP optimum and slack."""
    endpoints = [[('A', i), ('B', j)] for i, j in pairs]
    charge = matching(endpoints)
    double = matching(conflicts)
    optimum = 2 * len(pairs) - len(double)
    return charge, optimum, optimum - 2 * length


def solve(a, b, arcs_a, arcs_b, ka, kb):
    item = instance(a,b,arcs_a,arcs_b,ka,kb)
    if item is None:
        return None
    pairs, conflicts, length = item
    if certificates(pairs, conflicts, length)[2] < 0:
        return None
    parts = blocks(pairs)
    def visit(i, forbidden, chosen):
        if len(chosen) >= length:
            return sorted(pairs[v] for v in chosen)
        if len(chosen) + len(parts)-i < length:
            return None
        for v in parts[i]:
            if v not in forbidden:
                found = visit(i+1, forbidden | conflicts[v], [*chosen,v])
                if found is not None:
                    return found
        return visit(i+1,forbidden,chosen)
    return visit(0,set(),[])


if __name__ == '__main__':
    import json, sys
    p = json.load(sys.stdin)
    a,b,ka,kb = (p[k] for k in ('a','b','ka','kb'))
    ax,bx = (set(map(tuple,p[k])) for k in ('arcs_a','arcs_b'))
    print(json.dumps(solve(a,b,ax,bx,ka,kb)))
