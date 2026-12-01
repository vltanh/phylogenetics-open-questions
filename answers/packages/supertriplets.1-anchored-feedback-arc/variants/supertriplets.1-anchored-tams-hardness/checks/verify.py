from functools import lru_cache
from itertools import combinations, permutations, product

# Enumerate rooted hierarchies (including multifurcations), not views.
def partitions(xs):
    if not xs:
        yield ()
        return
    x, *rest = xs
    for p in partitions(rest):
        yield (frozenset([x]),) + p
        for i in range(len(p)):
            yield p[:i] + (p[i] | {x},) + p[i+1:]

@lru_cache(None)
def trees(xs):
    if len(xs) == 1:
        return (frozenset(),)
    out = []
    for p in partitions(sorted(xs)):
        if len(p) < 2:
            continue
        for children in product(*(trees(b) for b in p)):
            out.append(frozenset([xs]).union(*children))
    assert len(out) == len(set(out))
    return tuple(out)

def penalty(t, a, b, x):
    def display(i,j,k):
        return any(i in c and j in c and k not in c for c in t)
    if display(x,a,b):
        return 0
    if display(x,b,a) or display(a,b,x):
        return 2
    return 1

for n in range(2,5):
    x = n
    pairs = list(combinations(range(n),2))
    ts = trees(frozenset(range(n+1)))
    orders = [dict(zip(order,range(n))) for order in permutations(range(n))]
    checked = 0
    for orient in product((0,1), repeat=len(pairs)):
        arcs = [(a,b) if o == 0 else (b,a) for (a,b),o in zip(pairs,orient)]
        best_tree = min(sum(penalty(t,a,b,x) for a,b in arcs) for t in ts)
        best_order = min(sum(r[a]>r[b] for a,b in arcs) for r in orders)
        assert best_tree == 2*best_order
        checked += 1
    print(f'n={n}: {checked} tournaments, {len(ts)} rooted trees, exact equality')
