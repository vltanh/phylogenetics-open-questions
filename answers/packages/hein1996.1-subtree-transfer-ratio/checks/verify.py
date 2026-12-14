"""Check the linear tree traversal against enumeration of all marked lifts."""
from functools import cache
from itertools import combinations_with_replacement
from marker import common_receivers
from moves import transfers


@cache
def trees(leaves):
    if len(leaves) == 1:
        return (leaves[0],)
    out = []
    for mask in range(1, 2 ** len(leaves) - 1, 2):
        left = tuple(x for i, x in enumerate(leaves) if mask & (1 << i))
        right = tuple(x for x in leaves if x not in left)
        out.extend((a, b) for a in trees(left) for b in trees(right))
    return tuple(out)


def partitions(labels):
    if not labels:
        yield ()
        return
    x, *rest = labels
    for p in partitions(rest):
        yield (frozenset({x}),) + p
        for j, b in enumerate(p):
            yield p[:j] + (b | {x},) + p[j+1:]


@cache
def paths(t):
    if isinstance(t, int):
        return {t: ()}
    return {x: (i,) + path for i, c in enumerate(t) for x, path in paths(c).items()}


@cache
def hull(t, b):
    paths_b = [paths(t)[x] for x in b]
    common = min(paths_b, key=len)
    while not all(p[:len(common)] == common for p in paths_b):
        common = common[:-1]
    return frozenset(p[:j] for p in paths_b for j in range(len(common), len(p) + 1))


@cache
def clades(t, b):
    return frozenset(c for sub in subtrees(t) if (c := frozenset(paths(sub)) & b))


def subtrees(t):
    yield t
    if isinstance(t, tuple):
        for child in t:
            yield from subtrees(child)


@cache
def signature(t, p):
    used = set()
    for b in p:
        h = hull(t, b)
        if used & h:
            return None
        used.update(h)
    return tuple(clades(t, b) for b in p)


def encoding(t, p):
    block = {x: i for i, b in enumerate(p) for x in b}
    children, labels = [], {}
    def visit(s):
        sons = () if isinstance(s, int) else tuple(map(visit, s))
        v = len(children)
        children.append(sons)
        if not sons:
            labels[v] = block[s]
        return v
    visit(t)
    return children, labels


@cache
def restriction(t, labels):
    if isinstance(t, int):
        return t if t in labels else None
    l, r = (restriction(u, labels) for u in t)
    if l is None:
        return r
    if r is None:
        return l
    return (l, r) if min(paths(l)) < min(paths(r)) else (r, l)


def check_path(a, b, p, n):
    labels = frozenset(range(n))
    current = a
    steps = 0
    for moved, host, new in transfers(a, b, p, n):
        assert moved < labels and host and host <= labels - moved
        assert moved in clades(current, labels) and moved in clades(new, labels)
        assert moved | host in clades(new, labels)
        assert restriction(current, moved) == restriction(new, moved)
        assert restriction(current, labels-moved) == restriction(new, labels-moved)
        assert restriction(current, labels) != restriction(new, labels)
        assert sorted(leaf_list(new)) == list(range(n))
        current = new
        steps += 1
    assert steps < len(p) and restriction(current, labels) == b


def leaf_list(tree):
    if isinstance(tree, int):
        yield tree
    else:
        for branch in tree:
            yield from leaf_list(branch)


def distances(ts, full):
    # Enumerate the move graph independently by equality of the pendant and
    # residual restrictions. Each such pair of restrictions defines a clique.
    cliques = {}
    graph = {t: set() for t in ts}
    for t in ts:
        for b in clades(t, full) - {full}:
            key = restriction(t, b), restriction(t, full-b)
            cliques.setdefault(key, set()).add(t)
    for group in cliques.values():
        for t in group:
            graph[t].update(group - {t})
    for s in ts:
        todo = [s]
        lengths = {s: 0}
        for t in todo:
            for u in graph[t]:
                if u not in lengths:
                    lengths[u] = lengths[t] + 1
                    todo.append(u)
        for t in ts:
            yield (s, t), lengths[t]


def verify(n):
    labels = tuple(range(n))
    ts, ps = trees(labels), tuple(partitions(labels))
    exact = dict(distances(ts, frozenset(labels)))
    pairs = good = gap_one = 0
    for a, b in combinations_with_replacement(ts, 2):
        pairs += 1
        lo, high = n + 2, n + 2
        for p in ps:
            s = signature(a, p)
            if s is None or s != signature(b, p):
                continue
            good += 1
            ma, mb = (a, n), (b, n)
            single = (frozenset({n}),) + p
            assert signature(ma, single) is not None
            assert signature(ma, single) == signature(mb, single)
            check_path(a, b, single, n)
            direct = set()
            for i, block in enumerate(p):
                lift = p[:i] + (block | {n},) + p[i+1:]
                x = signature(ma, lift)
                if x is not None and x == signature(mb, lift):
                    direct.add(i)
                    check_path(a, b, lift, n)
            assert common_receivers(encoding(a, p), encoding(b, p)) == direct
            lo, high = min(lo, len(p)), min(high, len(p) + (not direct))
        assert exact[a, b] == high - 1
        assert high - lo in {0, 1}
        gap_one += high - lo
    print(f"{n} leaves, {pairs} tree pairs, {good} feasible partitions, {gap_one} strict gaps")
    return gap_one


if __name__ == "__main__":
    assert sum(verify(n) for n in range(1, 6)) > 0
