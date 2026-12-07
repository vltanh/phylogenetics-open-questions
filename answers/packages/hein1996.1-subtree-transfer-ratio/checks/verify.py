"""Check the linear tree traversal against enumeration of all marked lifts."""
from functools import cache
from itertools import combinations_with_replacement
from marker import common_receivers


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


def verify(n):
    labels = tuple(range(n))
    ts, ps = trees(labels), tuple(partitions(labels))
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
            direct = set()
            for i, block in enumerate(p):
                lift = p[:i] + (block | {n},) + p[i+1:]
                x = signature(ma, lift)
                if x is not None and x == signature(mb, lift):
                    direct.add(i)
            assert common_receivers(encoding(a, p), encoding(b, p)) == direct
            lo, high = min(lo, len(p)), min(high, len(p) + (not direct))
        assert high - lo in {0, 1}
        gap_one += high - lo
    print(f"{n} leaves, {pairs} tree pairs, {good} feasible partitions, {gap_one} strict gaps")
    return gap_one


if __name__ == "__main__":
    assert sum(verify(n) for n in range(1, 6)) > 0
