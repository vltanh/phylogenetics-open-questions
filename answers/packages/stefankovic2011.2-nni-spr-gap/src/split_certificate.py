"""Exact weighted split certificates on five taxa and on a pendant-clade lift."""

from functools import cache
from itertools import combinations


CHERRIES = tuple(combinations(range(5), 2))
CORE = tuple((a, b) for a, b in combinations(CHERRIES, 2) if not (set(a) & set(b)))
TRAP = ((0, 4), (1, 2))
MODE = ((0, 3), (1, 4))
BRIDGE = ((0, 2), (1, 4))
WEIGHT = {(1, 2): 1, (0, 4): 2, (1, 4): 3, (0, 3): 1}


def core_score(tree):
    return 2 * sum(WEIGHT.values()) - sum(WEIGHT.get(cherry, 0) for cherry in tree)


def delete_leaf(tree, leaf):
    old_cherry = frozenset(next(c for c in tree if leaf not in c))
    return frozenset((old_cherry, frozenset(range(5)) - old_cherry - {leaf}))


def leaf_spr_moves(before, after):
    return tuple(leaf for leaf in range(5)
                 if before != after and delete_leaf(before, leaf) == delete_leaf(after, leaf))


@cache
def leaves(tree):
    if isinstance(tree, int):
        return 1 << tree
    return leaves(tree[0]) | leaves(tree[1])


def join(a, b):
    return (a, b) if leaves(a) < leaves(b) else (b, a)


@cache
def labelled_rooted_trees(n):
    """Binary trees on leaves 1,...,n, rooted next to the omitted anchor 0."""
    if n == 1:
        return (1,)

    def insert(t):
        yield join(t, n)
        if not isinstance(t, int):
            a, b = t
            for x in insert(a):
                yield join(x, b)
            for x in insert(b):
                yield join(a, x)

    return tuple(x for t in labelled_rooted_trees(n-1) for x in insert(t))


def nni(tree):
    if isinstance(tree, int):
        return
    a, b = tree
    if not isinstance(a, int):
        x, y = a
        yield join(join(x, b), y)
        yield join(join(y, b), x)
    if not isinstance(b, int):
        x, y = b
        yield join(join(x, a), y)
        yield join(join(y, a), x)
    for x in nni(a):
        yield join(x, b)
    for x in nni(b):
        yield join(a, x)


def clusters(tree):
    yield tree
    if not isinstance(tree, int):
        for child in tree:
            yield from clusters(child)


def internal_splits(tree):
    return tuple(leaves(c) for c in list(clusters(tree))[1:] if not isinstance(c, int))


def replace(tree, leaf, clade):
    if isinstance(tree, int):
        return clade if tree == leaf else tree
    return join(replace(tree[0], leaf, clade), replace(tree[1], leaf, clade))


def graft(tree, place, clade):
    if tree == place:
        return join(tree, clade)
    if isinstance(tree, int):
        return tree
    return join(graft(tree[0], place, clade), graft(tree[1], place, clade))


def prune(tree, clade):
    if isinstance(tree, int):
        return tree
    left, right = tree
    if left == clade:
        return right
    if right == clade:
        return left
    return join(prune(left, clade), prune(right, clade))


@cache
def fitch_state(tree, split):
    if isinstance(tree, int):
        return (1 if split & (1 << tree) else 2), 0
    (a, u), (b, v) = (fitch_state(c, split) for c in tree)
    if a & b:
        return a & b, u + v
    return a | b, u + v + 1


def cut_score(tree, split):
    return fitch_state(join(0, tree), split)[1]


def from_core(cherries):
    """Convert two-cherry notation to the rooted tree under anchor 0."""
    center = next(i for i in range(5) if all(i not in c for c in cherries))
    a, b = cherries
    if 0 in b:
        a, b = b, a
    if 0 in a:
        return join(join(join(*b), center), next(i for i in a if i != 0))
    return join(join(*a), join(*b))


def lifted_splits(clade):
    """Integer coefficients for 2A, with pendant constants omitted."""
    group = leaves(clade)
    out = {}
    for cherry, weight in WEIGHT.items():
        split = sum(group if i == 2 else 1 << i for i in cherry)
        if split & 1:
            split ^= 1 | 2 | 8 | 16 | group
        out[split] = weight
    out.update({leaves(c): 2 for c in clusters(clade) if not isinstance(c, int)})
    return out


def repair_clade(tree, clade):
    displayed = {leaves(t): t for t in clusters(tree)}
    missing = [t for t in clusters(clade)
               if not isinstance(t, int) and leaves(t) not in displayed]
    if not missing:
        return None
    left, right = min(missing, key=lambda t: leaves(t).bit_count())
    a, b = displayed[leaves(left)], displayed[leaves(right)]
    return graft(prune(tree, b), a, b)


def pure_dominance_census(n):
    """Number of rooted shape representatives and checked ordered target/start pairs."""
    def shape(tree):
        if isinstance(tree, int):
            return "."
        return "(" + "".join(sorted(map(shape, tree))) + ")"

    trees = labelled_rooted_trees(n-1)
    lookup = {t: i for i, t in enumerate(trees)}
    graph = [tuple(lookup[u] for u in nni(t)) for t in trees]
    reps = {}
    for t in trees:
        reps.setdefault(shape(t), t)
    for target in reps.values():
        score = [tuple(cut_score(t, split) for split in internal_splits(target)) for t in trees]
        start = lookup[target]
        reached = {start}
        stack = [start]
        while stack:
            i = stack.pop()
            for j in graph[i]:
                if j not in reached and all(a <= b for a, b in zip(score[i], score[j])):
                    reached.add(j)
                    stack.append(j)
        fitch_state.cache_clear()
        assert len(reached) == len(trees)
    return len(reps), len(reps) * len(trees)
