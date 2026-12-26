"""Exact linked parsimony on the Althaus–Naujoks distinct-edge family."""

from functools import lru_cache
from itertools import product


def pattern_runs(columns):
    """Return (canonical columns, run lengths, original run indices)."""
    patterns, weights, inverse = [], [], []
    for column in columns:
        labels = {}
        pattern = tuple(labels.setdefault(state, len(labels)) for state in column)
        if len(labels) <= 1:
            inverse.append(None)
            continue
        if patterns and patterns[-1] == pattern:
            weights[-1] += 1
        else:
            patterns.append(pattern)
            weights.append(1)
        inverse.append(len(patterns) - 1)
    return tuple(patterns), tuple(weights), tuple(inverse)


def join_masks(left, right, weights):
    masks, cost = [], 0
    for a, b, weight in zip(left, right, weights):
        overlap = a & b
        masks.append(overlap or (a | b))
        if not overlap:
            cost += weight
    return tuple(masks), cost


def splits(subset):
    """All unordered nontrivial bipartitions of a bit set."""
    first = subset & -subset
    rest = subset ^ first
    right = rest
    while right:
        yield subset ^ right, right
        right = (right - 1) & rest


def subtree_tables(leaf_masks, weights, tagged=()):
    """Compute minimum baseline and a witness by root masks and tag data.

    A negative tag state denotes absence. An empty tag state denotes an
    already validated path between both tags. Only a one-tag subtree needs
    to retain its distance from the root, capped at 4.
    """
    leaf_tag = {leaf: offset for offset, leaf in enumerate(tagged)}
    no_tags = (-1,) * len(tagged)

    def combine_tags(first, second):
        if not first or not second:
            return ()
        combined = tuple(min(4, max(a, b) + 1) if max(a, b) >= 0 else -1
                         for a, b in zip(first, second))
        if all(d >= 0 for d in combined):
            return () if sum(combined) >= 4 else None
        return combined

    @lru_cache(maxsize=None)
    def table(subset):
        if subset.bit_count() == 1:
            leaf = subset.bit_length() - 1
            tags = list(no_tags)
            if leaf in leaf_tag:
                tags[leaf_tag[leaf]] = 0
            return {(leaf_masks[leaf], tuple(tags)): (0, leaf)}
        result = {}
        for left, right in splits(subset):
            for (a, tags_a), (cost_a, tree_a) in table(left).items():
                for (b, tags_b), (cost_b, tree_b) in table(right).items():
                    tags = combine_tags(tags_a, tags_b)
                    if tags is None:
                        continue
                    masks, penalty = join_masks(a, b, weights)
                    cost = cost_a + cost_b + penalty
                    key = masks, tags
                    if key not in result or cost < result[key][0]:
                        result[key] = cost, (tree_a, tree_b)
        return result

    return table


def solve_uncompressed(taxa, columns, alpha):
    """Return (minimum cost, recombinant tree, augmented backbone, schedule).

    Columns contain one state per taxon. True leaves are indexed 0 to
    taxa-1 and the two dummy leaves use taxa and taxa+1. The schedule covers
    the original columns. The switch penalty alpha is nonnegative.
    """
    columns = tuple(columns)
    if taxa < 4 or alpha < 0 or any(len(column) != taxa for column in columns):
        raise ValueError("Require at least four taxa, rectangular columns, and alpha >= 0")
    patterns, weights, inverse = pattern_runs(columns)
    masks = tuple(tuple(1 << pattern[leaf] for pattern in patterns) for leaf in range(taxa))
    unrestricted = tuple((1 << (max(pattern) + 1)) - 1 for pattern in patterns)
    recombinant = subtree_tables(masks, weights)
    schedules = [(0, *tail) for tail in product(range(2), repeat=len(weights) - 1)] if weights else [()]
    all_leaves = (1 << taxa) - 1
    both_dummies = (1 << taxa) | (1 << (taxa + 1))
    best = None
    for red in range(1, all_leaves):
        blue = all_leaves ^ red
        if blue.bit_count() < 3:
            continue
        outgroup_bit = blue & -blue
        outgroup = outgroup_bit.bit_length() - 1
        rest = (blue ^ outgroup_bit) | both_dummies
        for (root_masks, _), (red_cost, red_tree) in recombinant(red).items():
            for schedule in schedules:
                dummy_masks = tuple(tuple(mask if chosen == tag else any_state
                                          for mask, chosen, any_state in zip(root_masks, schedule, unrestricted))
                                    for tag in range(2))
                table = subtree_tables(masks + dummy_masks, weights, (taxa, taxa + 1))
                switches = sum(a != b for a, b in zip(schedule, schedule[1:]))
                for (blue_masks, _), (blue_cost, tree) in table(rest).items():
                    _, edge_cost = join_masks(blue_masks, masks[outgroup], weights)
                    cost = red_cost + blue_cost + edge_cost + alpha * switches
                    if best is None or cost < best[0]:
                        best = cost, red_tree, (outgroup, tree), schedule
                table.cache_clear()
    cost, red_tree, backbone, schedule = best
    parent = schedule[0] if schedule else 0
    expanded = []
    for run in inverse:
        if run is not None:
            parent = schedule[run]
        expanded.append(parent)
    return cost, red_tree, backbone, tuple(expanded)


def solve(taxa, columns, alpha):
    """Solve exactly, retaining at most four copies of each complete row."""
    columns = tuple(columns)
    if taxa < 4 or alpha < 0 or any(len(column) != taxa for column in columns):
        raise ValueError("Require at least four taxa, rectangular columns, and alpha >= 0")
    types = {}
    for leaf in range(taxa):
        row = tuple(column[leaf] for column in columns)
        types.setdefault(row, []).append(leaf)
    retained = sorted(leaf for group in types.values() for leaf in group[:4])
    core = tuple(tuple(column[leaf] for leaf in retained) for column in columns)
    cost, red, blue, schedule = solve_uncompressed(len(retained), core, alpha)
    add_at = {group[0]: group[4:] for group in types.values() if len(group) > 4}

    def expand(tree):
        if isinstance(tree, tuple):
            return tuple(map(expand, tree))
        if tree >= len(retained):
            return taxa + tree - len(retained)
        leaf = retained[tree]
        tips = [leaf, *add_at.get(leaf, ())]
        while len(tips) > 1:
            pairs = zip(tips[::2], tips[1::2])
            tips = list(pairs) + (tips[-1:] if len(tips) % 2 else [])
        return tips[0]

    return cost, expand(red), expand(blue), schedule
