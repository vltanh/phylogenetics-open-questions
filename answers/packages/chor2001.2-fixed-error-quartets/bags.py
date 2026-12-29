"""Exact weighted Maximum Quartet Consistency from an ordered rooted tree decomposition."""

from itertools import combinations


def insert_rooted(t, x):
    yield (t, x)
    if isinstance(t, tuple):
        left, right = t
        for enlarged in insert_rooted(left, x):
            yield enlarged, right
        for enlarged in insert_rooted(right, x):
            yield left, enlarged


def insertions(t, x):
    if t is None:
        yield x
    elif not isinstance(t, tuple):
        yield t, x
    else:
        root, other = t
        for enlarged in insert_rooted(other, x):
            yield root, enlarged


def topologies(taxa):
    out = [None]
    for x in sorted(taxa):
        out = [v for t in out for v in insertions(t, x)]
    return out


def displays(t, four):
    """The pair containing the least taxon determines the quartet code 1, 2, or 3."""
    position = {x: 1 << i for i, x in enumerate(four)}
    split = set()
    def walk(v):
        if isinstance(v, tuple):
            m = walk(v[0]) | walk(v[1])
        else:
            m = position.get(v, 0)
        if m.bit_count() == 2:
            split.add(m if m & 1 else 15 ^ m)
        return m
    walk(t)
    assert len(split) == 1
    return (split.pop() ^ 1).bit_length()-1


def key(t, taxa):
    return tuple(displays(t, f) for f in combinations(sorted(taxa), 4))


def row_index(row):
    a, b, c, d, weight = row
    f = tuple(sorted((a, b, c, d)))
    if len(set(f)) != 4 or type(weight) is not int:
        raise ValueError('a quartet needs four different labels and an integer weight')
    side = (a, b) if f[0] in (a, b) else (c, d)
    partner = next(x for x in side if x != f[0])
    return f, f.index(partner), weight


def solve(bags, rows):
    """Each bag is (parent index or None, iterable of distinct integer taxon labels)."""
    rows = list(rows)
    bags = [(p, frozenset(x)) for p, x in bags]
    if not bags or bags[0][0] is not None:
        raise ValueError('a nonempty rooted decomposition is required')
    child = [[] for _ in bags]
    seen = set(bags[0][1])
    for i, (p, taxa) in enumerate(bags[1:], 1):
        if type(p) is not int or not 0 <= p < i:
            raise ValueError('list a parent before its child')
        if not (taxa & seen) <= bags[p][1]:
            raise ValueError('running intersection failed')
        seen |= taxa
        child[p].append(i)
    local = [[] for _ in bags]
    for row in rows:
        f, code, weight = row_index(row)
        i = next((i for i, (_, b) in enumerate(bags) if set(f) <= b), None)
        if i is None:
            raise ValueError('a quartet has no containing bag')
        local[i].append((f, code, weight))

    # For each separator topology, retain the best child cost and its local tree.
    messages = [{} for _ in bags]
    for i in reversed(range(len(bags))):
        p, taxa = bags[i]
        sep = taxa & bags[p][1] if p is not None else frozenset()
        for t in topologies(taxa):
            lookup = {f: displays(t, f) for f in combinations(sorted(taxa), 4)}
            def project(S):
                return tuple(lookup[f] for f in combinations(sorted(S), 4))
            cost = sum(w for f, c, w in local[i] if lookup[f] == c)
            cost += sum(messages[j][project(taxa & bags[j][1])][0] for j in child[i])
            address = project(sep)
            if address not in messages[i] or messages[i][address][0] < cost:
                messages[i][address] = (cost, t)

    optimum, tree = messages[0][()]
    used = set(bags[0][1])
    for i, (p, taxa) in enumerate(bags[1:], 1):
        common = set(taxa & used)
        child_tree = messages[i][key(tree, common)][1]
        for x in sorted(taxa - used):
            common.add(x)
            desired = key(child_tree, common)
            tree = next(v for v in insertions(tree, x) if key(v, common) == desired)
        used |= taxa
    achieved = sum(w for f, c, w in map(row_index, rows) if displays(tree, f) == c)
    assert achieved == optimum
    return optimum, tree
