"""Decode binary source trees with nonnegative leaf labels and negative internal vertices."""

from itertools import combinations


def taxa_of(tree):
    return {node for node in tree if node >= 0}


def copy_tree(tree):
    return {node: set(neighbors) for node, neighbors in tree.items()}


def delete_leaf(tree, leaf):
    """Delete a present leaf and suppress its neighbor when it becomes bivalent."""
    neighbors = tree.pop(leaf)
    if not neighbors:
        return
    parent, = neighbors
    tree[parent].remove(leaf)
    if parent < 0 and len(tree[parent]) == 2:
        x, y = tree.pop(parent)
        tree[x].remove(parent)
        tree[y].remove(parent)
        tree[x].add(y)
        tree[y].add(x)


def restrict(tree, keep):
    result = copy_tree(tree)
    for leaf in taxa_of(tree) - set(keep):
        delete_leaf(result, leaf)
    return result


def contract_sources(sources, keep, drop):
    for source in sources:
        if drop not in source:
            continue
        if keep in source:
            delete_leaf(source, drop)
            continue
        neighbors = source.pop(drop)
        source[keep] = neighbors
        for node in neighbors:
            source[node].remove(drop)
            source[node].add(keep)


def refutations(taxa, sources, track_indices):
    zero = set if track_indices else int
    result = {pair: zero() for pair in combinations(sorted(taxa), 2)}
    for index, tree in enumerate(sources):
        leaves = sorted(taxa_of(tree))
        if len(leaves) < 4:
            continue
        parent = {leaf: next(iter(tree[leaf])) for leaf in leaves}
        for x, y in combinations(leaves, 2):
            if parent[x] != parent[y]:
                if track_indices:
                    result[x, y].add(index)
                else:
                    result[x, y] += 1
    return result


def decode(taxa, sources, admissible=None, erasures=()):
    """Return an adjacency dictionary for the decoded tree.

    The optional admissible predicate receives source indices from the supplied
    list, with any erased indices omitted. The default rule minimizes the
    number of refuting sources and does not require an error budget.
    Sources are finite adjacency dictionaries for unrooted binary trees.
    """
    active = set(taxa)
    if len(active) < 3 or any(x < 0 for x in active):
        raise ValueError("Supply at least three nonnegative taxon labels.")

    erased = set(erasures)
    current = [{} if i in erased else copy_tree(tree) for i, tree in enumerate(sources)]
    if any(not taxa_of(tree) <= active for tree in current):
        raise ValueError("A source contains a taxon outside the supplied taxon set.")

    history = []
    while len(active) > 3:
        rejected = refutations(active, current, track_indices=admissible is not None)
        if admissible is None:
            keep, drop = min(rejected, key=rejected.get)
        else:
            pair = next((pair for pair, indices in rejected.items()
                         if admissible(frozenset(indices))), None)
            if pair is None:
                raise ValueError("No pair meets the supplied error family.")
            keep, drop = pair
        history.append((keep, drop))
        contract_sources(current, keep, drop)
        active.remove(drop)

    result = {leaf: {-1} for leaf in active}
    result[-1] = active.copy()
    for vertex, (keep, drop) in enumerate(reversed(history), start=2):
        parent, = result[keep]
        join = -vertex
        result[parent].remove(keep)
        result[parent].add(join)
        result[keep] = {join}
        result[drop] = {join}
        result[join] = {keep, drop, parent}
    return result


def splits(tree):
    """Return the nontrivial bipartitions in canonical orientation."""
    leaves = taxa_of(tree)
    if len(leaves) < 4:
        return frozenset()
    root = min(leaves)
    parent = {root: None}
    order = [root]
    for v in order:
        for w in tree[v]:
            if w != parent[v]:
                parent[w] = v
                order.append(w)

    below = {node: {node} if node >= 0 else set() for node in order}
    result = set()
    for node in reversed(order[1:]):
        inside = below[node]
        outside = leaves - inside
        if len(inside) > 1 and len(outside) > 1:
            result.add(min(tuple(sorted(inside)), tuple(sorted(outside))))
        below[parent[node]].update(inside)
    return frozenset(result)


def disagreements(candidate, sources, erasures=()):
    """Return the actual error set on the original, nonerased source indices."""
    erased = set(erasures)
    return frozenset(
        i for i, tree in enumerate(sources)
        if i not in erased and splits(restrict(candidate, taxa_of(tree))) != splits(tree)
    )
