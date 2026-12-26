"""Independent topology and cost checks. No third-party packages are needed."""

from functools import cache
from itertools import combinations_with_replacement, product
from random import Random

from solve import backbone, choose, factors, hierarchy, least, solve, search, encodings


@cache
def topologies(taxa):
    if len(taxa) == 1:
        return (taxa[0],)
    ans = []
    for mask in range(1, 2**len(taxa)-1, 2):
        left = tuple(i for j, i in enumerate(taxa) if mask >> j & 1)
        right = tuple(i for i in taxa if i not in left)
        for a, b in product(topologies(left), topologies(right)):
            ans.append((a, b))
    return tuple(ans)


@cache
def fitch(tree, col):
    if isinstance(tree, int):
        return 0, frozenset([col[tree]])
    a, x = fitch(tree[0], col)
    b, y = fitch(tree[1], col)
    return a+b+(not x & y), (x & y) or (x | y)


@cache
def trees(n):
    if n == 1:
        return (0,)
    return tuple((0, z) for z in topologies(tuple(range(1, n))))


@cache
def scores(col):
    return tuple(fitch(t, col)[0] for t in trees(len(col)))


def optimum(cols):
    if not cols:
        return 0
    return min(map(sum, zip(*(scores(c) for c in cols))))


def validate(taxa, obj):
    rows = obj["labels"]
    assert all(list(x) == rows[i] for x, i in zip(taxa, obj["terminals"], strict=True))
    graph = [set() for _ in rows]
    length = 0
    for i, j in obj["edges"]:
        assert j not in graph[i] and i != j
        graph[i].add(j)
        graph[j].add(i)
        length += sum(a != b for a, b in zip(rows[i], rows[j], strict=True))
    seen = {0}
    todo = [0]
    while todo:
        for j in graph[todo.pop()] - seen:
            seen.add(j)
            todo.append(j)
    assert len(rows) == len(seen) == len(obj["edges"])+1
    assert length == obj["length"]


def check(taxa):
    obj = solve(taxa)
    validate(taxa, obj)
    cols = list(zip(*taxa))
    base = sum(len(set(a))-1 for a in cols)
    assert base == obj["baseline"]
    opt = optimum(cols)
    q = opt-base
    extra = sum(len(set(a))-1 for a in cols if len(set(a)) > 3)
    assert q >= 0 and opt <= obj["length"] <= base+2*(7*q+extra)*(16*q+2*extra)
    if not extra:
        assert (choose({i: factors(c) for i, c in enumerate(cols)}) is not None) == (q == 0)
        assert len(obj["residual"]) <= 3*q
    return q


def canonical(n):
    return [x for x in product(range(3), repeat=n)
            if tuple(dict.fromkeys(x)) == tuple(range(len(set(x))))]


def exact_cut(tree, ones):
    # Enumerate each assignment to the shared ports. Terminals are fixed.
    nodes = list(tree)
    best = len(nodes)+1
    common = None
    for mask in range(2**len(nodes)):
        selected = ones | {z for i, z in enumerate(nodes) if mask >> i & 1}
        value = 0
        for a, children in tree.items():
            values = {z in selected for z in [a]+(children or list(a))}
            value += len(values)-1
        if value < best:
            best, common = value, selected
        elif value == best:
            common = common & selected
    return best, common


def cut_test():
    rng = Random(801)
    for _ in range(12):
        n = 5
        cols = [rng.choice(canonical(n)) for _ in range(5)]
        sel, _ = backbone(cols)
        tree = hierarchy(frozenset(range(n)), sel)
        for flags in product((0, 1), repeat=n-1):
            words = [0, *flags]
            ones = {i for i, a in enumerate(words) if a}
            assert least(tree, words, {1}) == exact_cut(tree, ones)


def separator_test(cols, true):
    # Test the global exceptional marks and the local marks for each
    # true split against the actual output of the switching procedure.
    n = len(cols[0])
    root = frozenset(range(n))
    sel, _ = backbone(cols)
    clades = set(hierarchy(root, sel))
    marked = set().union(*(set(v) for i, v in sel.items()
                           if fitch(true, cols[i])[0] > len(set(cols[i])) - 1))
    t = set()

    def walk(tree):
        s = frozenset([tree]) if isinstance(tree, int) else walk(tree[0]) | walk(tree[1])
        t.add(s)
        return s

    walk(true)
    rings = {p - q for p in t for q in t if q < p and (p in clades or q in clades)}
    for d in t:
        loc = {min((s for s in clades if s >= d), key=len)}
        crossing = [s for s in clades & rings if s & d and s-d and d-s]
        if crossing:
            loc.add(min(crossing, key=len))
        for s in clades:
            free = s - set().union(*(z for z in marked | loc if z <= s))
            assert not free & d or not free - d, (cols, true, s, d)


def main():
    for rows in [[[]], [[], []], ["01", "01", "01"], ["00", "01", "10", "11"],
                 ["000", "010", "121", "121", "211", "321"]]:
        check(rows)
    for cols in combinations_with_replacement(canonical(5), 3):
        check(list(zip(*cols)))
    rng = Random(748)
    for n in (5, 6, 7):
        pool = canonical(n)
        for _ in range(45):
            cols = [rng.choice(pool) for _ in range(rng.randint(1, 10))]
            check(list(zip(*cols)))
            truth = min(trees(n), key=lambda t: sum(fitch(t, c)[0] for c in cols))
            separator_test(cols, truth)
            separator_test(cols, rng.choice(trees(n)))
    cut_test()
    for n in (4, 5):
        codes = list(encodings(tuple(range(n))))[1:]
        assert len(codes) == n**(n-2)
        assert all(len(set(a.values())) == n for a in codes)
    for taxa in [["000", "100", "211", "321", "310"], ["00", "11", "22", "33"],
                 ["00", "11", "22", "33", "03"], ["02", "10", "11", "22", "30"]]:
        obj = search(taxa)
        validate(taxa, obj)
        cols = list(zip(*taxa))
        opt = optimum(cols)
        q = opt - obj["baseline"]
        r = max(len(set(col)) for col in cols)
        assert opt <= obj["length"] <= obj["baseline"] + 4*(r+6)*(r+7)*q*q
    for rows in [["00", "01", "10", "11"], ["00", "01", "10", "20"]]:
        cols = list(zip(*rows))
        base = optimum(cols)
        t = 3
        assert optimum(cols*t) == t*base
        small = [rows[0]*2] + [x+rows[0] for x in rows[1:]] + [rows[0]+x for x in rows[1:]]
        assert optimum(list(zip(*small))) == 2*base
    print("Topology, separator, cut and amplification checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
