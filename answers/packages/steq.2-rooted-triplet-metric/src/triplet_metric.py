"""Two-pass rooted triplet dissimilarities without enumerating all third taxa."""

from fractions import Fraction
from heapq import heapify, heappop, heappush
from itertools import combinations


def pair(x, y):
    return (x, y) if x < y else (y, x)


def anchor_profile(tree, anchor, *, allowed_labels=None):
    """Map each other leaf to its attachment rank and off-path child."""
    nodes = [tree]
    parent = [None]
    children = [[]]
    locations = {}
    for i, node in enumerate(nodes):
        if isinstance(node, str):
            if node in locations:
                raise ValueError(f"repeated taxon in a gene tree: {node}")
            if allowed_labels is not None and node not in allowed_labels:
                raise ValueError(f"undeclared taxon in a gene tree: {node}")
            locations[node] = i
        else:
            for child in node:
                children[i].append(len(nodes))
                nodes.append(child)
                parent.append(i)
                children.append([])
    if anchor not in locations:
        return {}
    profile = {}
    rank = 0
    previous = locations[anchor]
    while parent[previous] is not None:
        connector = parent[previous]
        for sibling in children[connector]:
            if sibling == previous:
                continue
            group = [sibling]
            for vertex in group:
                node = nodes[vertex]
                if isinstance(node, str):
                    profile[node] = (rank, sibling)
                else:
                    group.extend(children[vertex])
        previous = connector
        rank += 1
    return profile


def anchor_counts(read_trees, anchor, all_orientations, *, allowed_labels=None):
    """Count triples at one anchor by comparing pairs of profile entries."""
    counts = {}
    for tree in read_trees():
        profile = anchor_profile(tree, anchor, allowed_labels=allowed_labels)
        for x, y in combinations(sorted(profile), 2):
            choices = counts.setdefault((x, y), [0, 0, 0, 0])
            choices[3] += 1
            rx, gx = profile[x]
            ry, gy = profile[y]
            if gx == gy:
                choices[2] += 1
            elif all_orientations:
                if rx < ry:
                    choices[0] += 1
                elif ry < rx:
                    choices[1] += 1
    return counts


def opposite_anchor(labels, first_counts):
    """Find a maximally distant taxon from the first by anchored majority."""
    best = labels[1]
    for y in labels[2:]:
        old, new = (0, 1) if best < y else (1, 0)
        comparison = first_counts.get(pair(best, y))
        if comparison is not None and comparison[old] > comparison[new]:
            best = y
    return best


def read_distances(labels, first, second, a, b):
    floor = Fraction(1, 3)
    result = {}
    for x, y in combinations(labels, 2):
        estimates = [floor]
        for anchor, table in ((a, first), (b, second)):
            if anchor != x and anchor != y:
                row = table.get((x, y))
                if row is not None:
                    estimates.append(Fraction(row[2], row[3]))
        result[x, y] = Fraction(3, 2) * (1 - max(estimates))
    return result


def estimate_distances(labels, read_trees):
    """Read the locus collection twice using a restartable zero-argument iterator."""
    labels = sorted(labels)
    allowed_labels = set(labels)
    if len(labels) < 3 or len(labels) != len(allowed_labels):
        raise ValueError("rooted triplet distances need at least three distinct taxa")
    a = labels[0]
    first = anchor_counts(read_trees, a, all_orientations=True, allowed_labels=allowed_labels)
    b = opposite_anchor(labels, first)
    second = anchor_counts(read_trees, b, all_orientations=False, allowed_labels=allowed_labels)
    return (a, b), read_distances(labels, first, second, a, b)


def upgma(labels, distances):
    """Rooted average-linkage topology and merge heights in O(n² log n) time."""
    labels = sorted(labels)
    trees = dict(enumerate(labels))
    sizes = dict.fromkeys(trees, 1)
    current = {(a, b): distances[labels[a], labels[b]]
               for a, b in combinations(trees, 2)}
    queue = [(d, a, b) for (a, b), d in current.items()]
    heapify(queue)
    heights = {}
    node = len(labels)
    while len(trees) > 1:
        d, a, b = heappop(queue)
        if a not in trees or b not in trees:
            continue
        first, second = trees.pop(a), trees.pop(b)
        na, nb = sizes.pop(a), sizes.pop(b)
        for x in trees:
            d1 = current.pop(pair(a, x))
            d2 = current.pop(pair(b, x))
            merged = (na * d1 + nb * d2) / (na + nb)
            current[x, node] = merged
            heappush(queue, (merged, x, node))
        del current[a, b]
        trees[node] = (first, second)
        sizes[node] = na + nb
        heights[trees[node]] = d
        node += 1
    return next(iter(trees.values())), heights
