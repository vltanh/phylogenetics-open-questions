"""Independent check using actual rooted clade hierarchies, not rank profiles.
Executed 2026-11-30:
n=2, trees=4, digraphs=4: OK
n=3, trees=26, digraphs=64: OK
n=4, trees=236, digraphs=4096: OK
"""
from itertools import permutations, combinations
from functools import lru_cache


def partitions(xs):
    if not xs:
        yield ()
        return
    x, *rest = xs
    for p in partitions(rest):
        yield ((x,),) + p
        for i, block in enumerate(p):
            yield p[:i] + ((x,) + block,) + p[i+1:]


@lru_cache(None)
def trees(xs):
    # Hierarchies represented by non-singleton clades, including root.
    if len(xs) <= 1:
        return (frozenset(),)
    from itertools import product
    out = []
    for p in partitions(list(xs)):
        if len(p) < 2:
            continue
        for children in product(*(trees(tuple(sorted(b))) for b in p)):
            out.append(frozenset({frozenset(xs)}).union(*children))
    assert len(out) == len(set(out))
    return tuple(out)


def arc_cost(t, a, u, v):
    if any(a in c and u in c and v not in c for c in t):
        return 0
    if any((a in c and v in c and u not in c) or
           (u in c and v in c and a not in c) for c in t):
        return 2
    return 1


def verify(n):
    vs = tuple(range(n))
    a = n
    arcs = tuple((u,v) for u in vs for v in vs if u != v)
    ts = trees(vs + (a,))
    tree_vectors = [tuple(arc_cost(t,a,u,v) for u,v in arcs) for t in ts]
    order_vectors = []
    for order in permutations(vs):
        pos = {v:i for i,v in enumerate(order)}
        order_vectors.append(tuple(2*(pos[u]>pos[v]) for u,v in arcs))
    # All digraphs, including antiparallel arcs. Trees independently enumerated.
    for mask in range(1 << len(arcs)):
        active = [i for i in range(len(arcs)) if (mask >> i) & 1]
        opt_t = min(sum(vec[i] for i in active) for vec in tree_vectors)
        opt_o = min(sum(vec[i] for i in active) for vec in order_vectors)
        assert opt_t == opt_o, (n,mask,opt_t,opt_o)
    print(f'n={n}, trees={len(ts)}, digraphs={1 << len(arcs)}: OK')


if __name__ == '__main__':
    for n in range(2,5):
        verify(n)
