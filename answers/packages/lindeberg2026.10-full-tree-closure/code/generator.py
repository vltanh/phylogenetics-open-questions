"""Exact smallest generators of the full LCA order of a rooted tree."""
from itertools import combinations, product


def label(a, b):
    return tuple(sorted({a, b}))


def tree_groups(tree):
    """Group cross-child pairs at their LCAs, suppressing unary vertices."""
    groups = {}
    pending = [(tree, False)]
    completed = []
    while pending:
        node, visited = pending.pop()
        if isinstance(node, str):
            completed.append((node,))
        elif not isinstance(node, (tuple, list)) or not node:
            raise ValueError("each internal vertex needs a nonempty child list")
        elif len(node) == 1:
            pending.append((node[0], False))
        elif not visited:
            pending.append((node, True))
            pending.extend((child, False) for child in reversed(node))
        else:
            children = completed[-len(node):]
            del completed[-len(node):]
            leaves = tuple(x for child in children for x in child)
            cluster = frozenset(leaves)
            if len(cluster) != len(leaves):
                raise ValueError("leaf labels must be unique")
            pairs = [label(a, b) for left, right in combinations(children, 2)
                     for a, b in product(left, right)]
            groups[cluster] = children, pairs
            completed.append(leaves)
    return completed[0], groups


def minimum_tree_generator(tree):
    """Construct a minimum from nested lists of child subtrees and string leaf names."""
    leaves, groups = tree_groups(tree)
    if len(leaves) == 2:
        pair = tuple(sorted(leaves))
        return {(pair, pair)}

    selected = set()
    for cluster, (children, pairs) in groups.items():
        if len(cluster) == 2:
            continue
        cherries = [(i, child) for i, child in enumerate(children) if len(child) == 2]
        if len(cluster) == 3 and cherries:
            cherry = tuple(sorted(cherries[0][1]))
            selected.update((cherry, pair) for pair in pairs)
            continue
        skipped = {}
        for i, (a, b) in cherries:
            # The last leaf of a sibling subtree cannot be first in a cherry.
            anchor = children[1 if i == 0 else 0][-1]
            skipped[label(a, anchor)] = label(a, b)
        cycle = [pair for pair in pairs if pair not in skipped]
        selected.update(zip(cycle, cycle[1:] + cycle[:1], strict=True))
        selected.update((source, target) for target, source in skipped.items())
    return selected


def tree_from_full_order(leaves, comparisons):
    """Check an explicit full order and recover its hierarchy in cubic time plus input size."""
    names = tuple(leaves)
    leaves = frozenset(names)
    if not leaves or len(leaves) != len(names) or not all(isinstance(x, str) for x in names):
        raise ValueError("provide a nonempty list of distinct string leaf labels")

    def read(p):
        if (not isinstance(p, (list, tuple)) or len(p) not in (1, 2)
                or not all(x in leaves for x in p) or len(set(p)) != len(p)):
            raise ValueError("expected a singleton or a pair of distinct leaf labels")
        return tuple(sorted(p))

    order = {(read(p), read(q)) for p, q in comparisons}
    masks = {}
    for p, q in order:
        if len(p) == 1:
            masks.setdefault(q, set()).update(p)
    n = len(leaves)
    if len(masks) != n * (n + 1) // 2 or any(masks[(x,)] != {x} for x in leaves):
        raise ValueError("missing or incorrect singleton predecessor information")
    clusters = {frozenset(mask) for mask in masks.values()}
    if len(clusters) > 2 * n - 1 or leaves not in clusters:
        raise ValueError("invalid cluster hierarchy")
    for a, b in combinations(clusters, 2):
        if not (a.isdisjoint(b) or a < b or b < a):
            raise ValueError("overlapping clusters in tree order")

    increasing = sorted(clusters, key=lambda c: (len(c), sorted(c)))
    children = {c: [] for c in increasing}
    for i, cluster in enumerate(increasing[:-1]):
        parent = next(c for c in increasing[i + 1:] if cluster < c)
        children[parent].append(cluster)
    rendered = {}
    for c in increasing:
        rendered[c] = next(iter(c)) if len(c) == 1 else [rendered[k] for k in children[c]]
    tree = rendered[leaves]
    for c, (_, pairs) in tree_groups(tree)[1].items():
        if any(masks[p] != c for p in pairs):
            raise ValueError("a label lacks its least cluster")
    expected = sum(len(c) * (len(c) + 1) // 2 for c in masks.values())
    if len(order) != expected or any(not masks[q].issuperset(p) for p, q in order):
        raise ValueError("incomplete or inconsistent full tree order")
    return tree
