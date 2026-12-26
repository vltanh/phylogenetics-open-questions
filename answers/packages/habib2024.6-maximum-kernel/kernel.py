"""Exact, uncapped small-instance reference solver for Habib et al.'s kernel.

Standard library only. Runtime grows with the number (2n-5)!! of unrooted
binary trees and 2**n masks. No claim of practical large-instance scaling.
Trees are adjacency dictionaries; leaf labels are 0,...,n-1 and internal
vertices have negative labels. A certificate contains the actual common tree
and one retained mask per input, so it can be checked without enumeration.
"""
from itertools import combinations


def split_family(tree, n):
    full = (1 << n) - 1
    sides = {0, full}
    for u in tree:
        for v in tree[u]:
            if u >= v:
                continue
            todo, seen, mask = [u], {v}, 0
            while todo:
                x = todo.pop()
                if x in seen:
                    continue
                seen.add(x)
                if 0 <= x < n:
                    mask |= 1 << x
                todo.extend(tree[x] - seen)
            sides.update((mask, full ^ mask))
    return frozenset(sides)


def restrict(family, mask):
    return frozenset(side & mask for side in family)


def binary_trees(n):
    if n < 3:
        raise ValueError("This unrooted reference enumeration requires n >= 3")
    trees = [{-1: {0, 1, 2}, 0: {-1}, 1: {-1}, 2: {-1}}]
    for leaf in range(3, n):
        nxt = []
        for tree in trees:
            for u in tree:
                for v in tree[u]:
                    if u >= v:
                        continue
                    out = {x: set(adj) for x, adj in tree.items()}
                    new = -leaf
                    out[u].remove(v)
                    out[v].remove(u)
                    out[u].add(new)
                    out[v].add(new)
                    out[new] = {u, v, leaf}
                    out[leaf] = {new}
                    nxt.append(out)
        trees = nxt
    return trees


def rooted_clusters(t):
    if isinstance(t, int):
        return frozenset((0, 1 << t))
    left, right = map(rooted_clusters, t)
    return left | right | {max(left) | max(right)}


def joined_tree(t, anchors):
    """Suppress the degree-two join root, giving an actual unrooted tree."""
    graph, next_node = {}, -1

    def add(tree):
        nonlocal next_node
        if isinstance(tree, int):
            graph[tree] = set()
            return tree
        u = next_node
        next_node -= 1
        graph[u] = set()
        for child in tree:
            v = add(child)
            graph[u].add(v)
            graph[v].add(u)
        return u

    u, v = add(t), add(anchors)
    graph[u].add(v)
    graph[v].add(u)
    return graph


def agreement_masks(a, b, n):
    """All maximum-cardinality agreement masks, allowing empty restrictions."""
    for size in range(n, -1, -1):
        out = []
        for taxa in combinations(range(n), size):
            mask = sum(1 << x for x in taxa)
            if restrict(a, mask) == restrict(b, mask):
                out.append(mask)
        if out:
            return out
    raise AssertionError("The empty restriction always agrees")


def validate_tree(tree, n):
    if set(range(n)) - tree.keys():
        return False
    if any(v not in tree or u not in tree[v] for u, adj in tree.items() for v in adj):
        return False
    if any(len(tree[u]) != (1 if 0 <= u < n else 3) for u in tree):
        return False
    seen, todo = set(), [0]
    while todo:
        u = todo.pop()
        if u not in seen:
            seen.add(u)
            todo.extend(tree[u] - seen)
    return len(seen) == len(tree) and sum(map(len, tree.values())) == 2 * (len(tree) - 1)


def validate_certificate(inputs, n, quota, common, masks):
    if not validate_tree(common, n) or len(inputs) != len(masks):
        return False
    fam = split_family(common, n)
    for tree, mask in zip(inputs, masks):
        if not validate_tree(tree, n) or mask < 0 or mask >= 1 << n:
            return False
        if mask.bit_count() < quota:
            return False
        if restrict(split_family(tree, n), mask) != restrict(fam, mask):
            return False
    return True


def solve(inputs, n, quota=4):
    """Return an exact maximum kernel certificate, or None if infeasible."""
    if quota < 0 or not inputs:
        raise ValueError("Require a nonempty profile and a nonnegative quota")
    if any(not validate_tree(t, n) for t in inputs):
        raise ValueError("Every input must be binary on the same labelled leaf set")
    if quota > n:
        return None
    families = [split_family(t, n) for t in inputs]
    best = None
    for tree in binary_trees(n):
        f = split_family(tree, n)
        masks = [agreement_masks(f, g, n)[0] for g in families]
        if min(m.bit_count() for m in masks) < quota:
            continue
        score = sum(m.bit_count() for m in masks)
        if best is None or score > best["score"]:
            best = {"score": score, "loss": len(inputs) * n - score,
                    "tree": tree, "masks": masks}
    if best is not None:
        assert validate_certificate(inputs, n, quota, best["tree"], best["masks"])
    return best
