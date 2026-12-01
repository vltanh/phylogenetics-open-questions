"""Direct exact RF by spanning-tree subtractions of duplicate reachability."""
from fractions import Fraction
from itertools import groupby
from distance import radix_signatures


def prepare(network):
    children, leaves = network
    if not children or set(leaves) != {i for i, row in enumerate(children) if not row}:
        raise ValueError("Label precisely the sinks of a nonempty network")
    if len(set(leaves.values())) != len(leaves):
        raise ValueError("Duplicate leaf label")
    n = len(children)
    parent = [None] * n
    tree = [[] for _ in children]
    extra = set()
    for v, row in enumerate(children):
        for w in row:
            if not v < w < n:
                raise ValueError("Supply a topologically ordered DAG")
            if parent[w] is None:
                parent[w] = v
                tree[v].append(w)
            else:
                extra.add(w)
    if any(p is None for p in parent[1:]):
        raise ValueError("Network must be rooted at zero")
    entry, end, labels = [0]*n, [0]*n, []
    stack = [(0, False)]
    clock = 0
    while stack:
        v, leaving = stack.pop()
        if leaving:
            end[v] = clock
        else:
            entry[v] = clock
            clock += 1
            if v in leaves:
                labels.append(leaves[v])
            stack.append((v, True))
            stack.extend((w, False) for w in reversed(tree[v]))
    return children, leaves, tree, sorted(extra, key=entry.__getitem__), entry, end, labels


def signatures(prepared, ranks, degree):
    children, leaves, tree, heads, entry, end, _ = prepared
    head_index = {v: i for i, v in enumerate(heads)}
    reachable = [0] * len(children)
    sums = [None] * len(children)
    for v in reversed(range(len(children))):
        mask = (1 << head_index[v]) if v in head_index else 0
        for w in children[v]:
            mask |= reachable[w]
        reachable[v] = mask
        if v in leaves:
            sums[v] = [ranks[leaves[v]] ** j for j in range(degree+1)]
        else:
            sums[v] = [sum(sums[w][j] for w in tree[v]) for j in range(degree+1)]
    for v, mask in enumerate(reachable):
        roots = [h for i, h in enumerate(heads) if mask >> i & 1 and h != v]
        roots.append(v)
        total = [0] * (degree+1)
        skip_before = -1
        for u in sorted(roots, key=entry.__getitem__):
            if entry[u] >= skip_before:
                skip_before = end[u]
                for j, value in enumerate(sums[u]):
                    total[j] += value
        yield tuple(total)


def direct_distance(first, second):
    a, b = prepare(first), prepare(second)
    if len(b[3]) < len(a[3]):
        a, b = b, a
    ranks = {x: i for i, x in enumerate(a[-1])}
    for x in b[-1]:
        if x not in ranks:
            ranks[x] = len(ranks)
    degree = 2*(1 + len(a[3]))
    rows = [(s, side) for side, item in enumerate((a, b)) for s in signatures(item, ranks, degree)]
    intersections = 0
    for _, group in groupby(radix_signatures(rows, degree, len(ranks)), key=lambda it: it[0]):
        count = [0, 0]
        for _, side in group:
            count[side] += 1
        intersections += min(count)
    return Fraction(len(rows)-2*intersections, 2)
