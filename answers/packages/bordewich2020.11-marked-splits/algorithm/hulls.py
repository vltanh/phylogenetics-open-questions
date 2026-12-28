"""Conditional four-tree solver with a supplied deletion forest."""

from collections import defaultdict
from dataclasses import dataclass

from graphs import Rejected, maps, order, profile, require
from markers import hull
from search import descendants, folds, guesses, length_vectors, subdivisions


@dataclass
class CutTree:
    outside: set
    paths: dict
    interior: set


def cut_tree(root, taxa, tree, blocks):
    parents, children = maps(root, tree)
    times = {v: i for i, v in enumerate(order(parents, children))}
    leaves = descendants(root, tree, taxa)
    inside = set()
    outside = set(tree)
    paths = defaultdict(list)
    for block in blocks:
        selected = hull(tree, block)
        require(not inside.intersection(selected), "overlapping hulls")
        inside.update(selected)
        for v in selected:
            for u in parents[v] & selected:
                key = block, leaves[v] & block
                paths[key].append((u, v))
                outside.remove((u, v))
    for path in paths.values():
        path.sort(key=lambda e: times[e[0]])
        require(all(e[1] == f[0] for e, f in zip(path, path[1:])), "broken segment")
    return CutTree(outside, dict(paths), inside)


def placement(root, taxa, trees, blocks):
    require(all(blocks) and frozenset().union(*blocks) == taxa | {root}
            and sum(map(len, blocks)) == len(taxa) + 1, "malformed partition")
    rows = [cut_tree(root, taxa, t, blocks) for t in trees]
    require(all(r.paths.keys() == rows[0].paths.keys() for r in rows), "different restrictions")
    bound = max(0, 2 * len(blocks) - 3)
    require(all(len(r.outside) <= bound for r in rows), "too many outside edges")
    active = {key for r in rows for key, path in r.paths.items() if len(path) > 1}
    result = []
    for row in rows:
        edges = row.outside | {e for key in active for e in row.paths[key]}
        require(len(edges) <= 6 * bound, "too many attachment sites")
        result.append(edges)
    return result


def aligned(root, taxa, paths, blocks):
    rows = [cut_tree(root, taxa, t, blocks) for t in paths]
    ties = set()
    for i, r in enumerate(rows[1:], 1):
        for key, start in rows[0].paths.items():
            other = r.paths[key]
            require(len(start) == len(other), "unaligned attachment positions")
            for (u, v), (a, b) in zip(start, other):
                ties.update((((0, u), (i, a)), ((0, v), (i, b))))
    slots = []
    for i, r in enumerate(rows):
        _, children = maps(root, paths[i])
        slots.append(sorted(v for v, cs in children.items() if v not in r.interior and len(cs) == 1))
    return tuple(sorted(ties)), slots


def with_forest(root, taxa, trees, forest, k, s, width=None):
    """Find a display given a promise on the forest and the invisible positions."""
    require(len(trees) == 4 and min(k, s) >= 0 and (width is None or width >= 0), "invalid bounds")
    taxa = frozenset(taxa)
    blocks = tuple(map(frozenset, forest))
    expected = tuple(profile(root, t, taxa, binary=True) for t in trees)
    if len(blocks) > k + 1 or (len(set(expected)) - 1).bit_length() > k:
        return None
    try:
        locations = placement(root, taxa, trees, blocks)
    except Rejected:
        return None

    def expand(i, sizes):
        if i == 4:
            yield ()
            return
        for tree in subdivisions(root, trees[i], (), sizes[i], locations[i]):
            for tail in expand(i + 1, sizes):
                yield (tree,) + tail

    for sizes in length_vectors(4, 4 * k):
        if max(sizes) > k or (min(sizes) == 0 and len(set(expected)) > 1):
            continue
        for paths in expand(0, sizes):
            try:
                anchor, slots = aligned(root, taxa, paths, blocks)
            except Rejected:
                continue
            for pairs in guesses(root, taxa, paths, min(s, k), width, slots):
                for network in folds(root, taxa, paths, anchor + pairs, k):
                    result = network.ordinary()
                    result.check(root, expected, k)
                    return result
    return None
