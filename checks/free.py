"""Weighted diameter score, exhaustive unlabeled shapes, and independent leaf permutations."""
from collections import defaultdict, deque, Counter
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import factorial, prod


def score(adj, weight):
    """Adjacency lists, no vertices of degree two, at least three leaves."""
    order = [0]
    parent = [-1] * len(adj)
    for v in order:
        for u in adj[v]:
            if u != parent[v]:
                parent[u] = v
                order.append(u)
    sizes = [int(len(a) == 1) for a in adj]
    for v in reversed(order[1:]):
        sizes[parent[v]] += sizes[v]
    n = sizes[0]
    total = best = 0
    down = [0] * len(adj)
    for v in reversed(order):
        first = second = 0
        for u in adj[v]:
            if parent[u] == v:
                k = min(sizes[u], n - sizes[u])
                w = weight(k) if k >= 2 else 0
                total += w
                length = w + down[u]
                if length > first:
                    first, second = length, first
                elif length > second:
                    second = length
        down[v] = first
        best = max(best, first + second)
    reference = sum(weight(min(i, n-i)) for i in range(2, n-1))
    return total + reference - 2 * best


@cache
def planted(n):
    if n == 1:
        return ((),)
    result = []

    def extend(rem, last, used):
        if rem == 0:
            if len(used) >= 2:
                result.append(tuple(sorted(used)))
            return
        for k in range(last, min(n-1, rem) + 1):
            for t in planted(k):
                if used and k == last and t < used[-1]:
                    continue
                extend(rem-k, k, used+[t])
    extend(n, 1, [])
    return tuple(result)


def graph(t):
    adj = [[]]

    def add(tree, parent):
        v = len(adj)
        adj.append([parent])
        adj[parent].append(v)
        for child in tree:
            add(child, v)
    add(t, 0)
    return adj


def free_code(adj):
    degrees = list(map(len, adj))
    tips = deque(i for i, d in enumerate(degrees) if d == 1)
    left = len(adj)
    while left > 2:
        k = len(tips)
        left -= k
        for _ in range(k):
            v = tips.popleft()
            for u in adj[v]:
                degrees[u] -= 1
                if degrees[u] == 1:
                    tips.append(u)

    def rooted(v, p):
        return tuple(sorted(rooted(u, v) for u in adj[v] if u != p))

    if len(tips) == 1:
        return (0, rooted(tips[0], -1))
    a, b = tips
    return (1, tuple(sorted([rooted(a, b), rooted(b, a)])))


def split_sets(adj):
    tips = [v for v in range(len(adj)) if len(adj[v]) == 1]
    bit = {v: 1 << i for i, v in enumerate(tips)}
    allbits = (1 << len(tips)) - 1
    found = set()

    def visit(v, p):
        result = bit.get(v, 0) + sum(visit(u, v) for u in adj[v] if u != p)
        if p != -1 and 1 < result.bit_count() < len(tips)-1:
            found.add(min(result, allbits ^ result))
        return result
    visit(0, -1)
    return found


@cache
def cats(n):
    res = set()
    full = (1 << n) - 1
    for perm in permutations(range(n)):
        splits = []
        mask = 0
        for k, a in enumerate(perm, 1):
            mask |= 1 << a
            if 2 <= k <= n-2:
                splits.append(min(mask, full ^ mask))
        res.add(frozenset(splits))
    return res


def BFS(adj, v):
    ds = {v: 0}
    q = deque([v])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in ds:
                ds[y] = ds[x] + 1
                q.append(y)
    return ds


def cap(d, p=0):
    return ((4 if d % 2 else 3) + p) * 2**(d//2-1)


def automorphisms(code):
    # At the center, only permutations of isomorphic hanging branches are possible.
    def forest(children):
        return prod(factorial(k) for k in Counter(children).values()) * prod(forest(t) for t in children)
    return forest(code[1])


def center_counts(n, labeled):
    zero = (F(0),) * (n+1)
    x = tuple(F(i == 1) for i in range(n+1))

    def add(a,b): return tuple(s+t for s,t in zip(a,b))
    def mul(a,b): return tuple(sum(a[i]*b[k-i] for i in range(k+1)) for k in range(n+1))
    def scale(a,k): return tuple(k*s for s in a)
    def sub(a,b): return add(a,scale(b,-1))
    def subst(a,k): return tuple(a[i//k] if i%k == 0 else 0 for i in range(n+1))

    def pair(a):
        return scale(add(mul(a,a),zero if labeled else subst(a,2)),F(1,2))

    def triple(a):
        pure=mul(mul(a,a),a)
        mixed=zero if labeled else add(scale(mul(a,subst(a,2)),3),scale(subst(a,3),2))
        return scale(add(pure,mixed),F(1,6))
    bounded={-1:zero,0:x}
    for h in range(1,n):
        bounded[h]=add(x,pair(bounded[h-1]))
    values={}
    for h in range(1,(n+1)//2+1):
        arm=sub(bounded[h-1],bounded.get(h-2,zero))
        even=add(triple(arm),mul(pair(arm),bounded.get(h-2,zero)))
        odd=pair(sub(bounded[h],bounded[h-1]))
        values[2*h]=even[n]*(factorial(n) if labeled else 1)
        values[2*h+1]=odd[n]*(factorial(n) if labeled else 1)
    return values


def check():
    for n in range(3, 13):
        seen = set()
        prof = {}
        separations = []
        shape_counts = Counter()
        label_counts = Counter()
        allmax = binmax = 0
        for t in planted(n-1):
            adj = graph(t)
            key = free_code(adj)
            if key in seen:
                continue
            seen.add(key)
            initial = BFS(adj, 0)
            far = max(initial, key=initial.get)
            diam = max(BFS(adj, far).values())
            i = len(adj) - n
            b = score(adj, lambda s: 1)
            assert b == n + i - 2*diam
            allmax = max(b, allmax)
            if all(len(a) <= 3 for a in adj):
                shape_counts[diam] += 1
                label_counts[diam] += factorial(n) // automorphisms(key)
                binmax = max(b, binmax)
                profile = tuple(sorted(min(x.bit_count(), n-x.bit_count()) for x in split_sets(adj)))
                if profile in prof and prof[profile][0] != diam:
                    if n == 11 and len(separations) == 0:
                        print("Witness pair (root at an added leaf)", prof[profile], (diam,t),profile)
                    separations.append(profile)
                else:
                    prof[profile] = (diam,t)
            if n <= 7:
                splits = split_sets(adj)
                for w in [lambda s: 1, lambda s: s*s, lambda s: int(s%2==1)]:
                    direct = min(sum(w(min(x.bit_count(),n-x.bit_count())) for x in splits^c) for c in cats(n))
                    assert score(adj,w)==direct
        d0 = next(d for d in range(2,n+1) if cap(d)>=n)
        assert binmax == 2*(n-1-d0)
        diff = min(2*d + max(0,(n + 2**(d//2-1)-1)//2**(d//2-1) - (3+d%2))
                   for d in range(2,d0+1))
        assert allmax == 2*n-2-diff
        for labeled, oracle in [(False, shape_counts),(True, label_counts)]:
            assert {d:v for d,v in center_counts(n,labeled).items() if v} == dict(oracle)
        assert sum(label_counts.values()) == prod(range(1,2*n-4,2))
        if n == 11:
            assert (2,2,2,2,3,3,4,5) in separations
        print(f"{n} leaves, {len(seen)} unrooted shapes, maxima {binmax} and {allmax}")


if __name__ == "__main__":
    check()
