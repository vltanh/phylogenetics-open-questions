"""Reference estimators. Keys of the distance dictionary are ordered taxon pairs."""

from fractions import Fraction
from itertools import combinations


def pair(a, b):
    return (a, b) if a < b else (b, a)


def components(vertices, edges):
    parent = {v: v for v in vertices}

    def representative(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for a, b in edges:
        parent[representative(a)] = representative(b)
    by_root = {}
    for v in vertices:
        by_root.setdefault(representative(v), set()).add(v)
    return list(by_root.values())


def matching_topology(taxa, distances, anchor, tolerance):
    """Recover clades rooted at the neighbor of anchor under the matching mask."""
    missing = [p for p in combinations(sorted(taxa), 2) if p not in distances]
    endpoints = [x for p in missing for x in p]
    if len(set(endpoints)) != len(endpoints):
        return None

    rest = set(taxa) - {anchor}
    triples = []
    for x, y, z in combinations(sorted(rest), 3):
        resolutions = ((x, y, z), (x, z, y), (y, z, x))
        sums = {}
        for i, (u, v, w) in enumerate(resolutions):
            opposite = (pair(u, v), pair(anchor, w))
            if all(p in distances for p in opposite):
                sums[i] = sum(distances[p] for p in opposite)
        if len(sums) == 3:
            best = min(sums, key=sums.get)
        else:
            i, j = sums
            if abs(sums[i]-sums[j]) <= tolerance:
                best = next(k for k in range(3) if k not in sums)
            else:
                best = i if sums[i] < sums[j] else j
        triples.append(resolutions[best])

    def build(clade, positive):
        if len(clade) <= 1:
            return set()
        subclades = components(clade, ((u, v) for u, v, _ in positive))
        if len(subclades) != 2:
            return None
        result = {frozenset(clade)}
        for child in subclades:
            new = build(child, [(u, v, w) for u, v, w in positive
                                if {u, v, w} <= child])
            if new is None:
                return None
            result |= new
        return result

    return build(rest, triples)


def anchored_tree(taxa, distances, anchor):
    """Return leaf labels, binary merge records and clipped edge lengths.

    Leaf identifiers index the label list, starting at the anchor. Merge k gets
    identifier len(labels)+k. Each merge records its children and depth. Edges
    point away from the anchor and store (parent, child, length).
    """
    taxa = set(taxa)
    if anchor not in taxa or len(taxa) < 3:
        return None
    labels = [anchor, *sorted(taxa-{anchor})]
    index = {x: i for i, x in enumerate(labels)}
    depths = [0]+[distances.get(pair(anchor, x)) for x in labels[1:]]
    if any(d is None for d in depths):
        return None

    events = []
    for (x, y), d in distances.items():
        if x == anchor or y == anchor or x == y or x not in index or y not in index:
            continue
        i, j = index[x], index[y]
        events.append(((depths[i]+depths[j]-d)/2, i, j))

    roots = list(range(len(labels)))
    sizes = [1]*len(labels)
    nodes = roots[:]
    merges = []
    edges = []

    def root(v):
        while roots[v] != v:
            roots[v] = roots[roots[v]]
            v = roots[v]
        return v

    for h, i, j in sorted(events, reverse=True):
        a, b = root(i), root(j)
        if a == b:
            continue
        if sizes[a] < sizes[b]:
            a, b = b, a
        roots[b] = a
        sizes[a] += sizes[b]
        left, right = nodes[a], nodes[b]
        nodes[a] = len(depths)
        merges.append((left, right, h))
        depths.append(h)
        for child in (left, right):
            edges.append((nodes[a], child, max(0, depths[child]-h)))
    if len(merges) != len(labels)-2:
        return None
    edges.append((0, len(depths)-1, max(0, depths[-1])))
    return labels, merges, edges


def anchored_topology(taxa, distances, anchor):
    """Expand the compact reconstruction into an explicit clade dictionary."""
    tree = anchored_tree(taxa, distances, anchor)
    if tree is None:
        return None
    labels, merges, _ = tree
    members = [frozenset([x]) for x in labels]
    heights = {}
    for i, j, h in merges:
        clade = members[i] | members[j]
        members.append(clade)
        heights[clade] = h
    return heights


def certified_topology(taxa, distances, anchor, epsilon):
    """Certify the topology of every fitting positive binary tree or abstain.

    Distances and epsilon are interpreted as exact rationals. No existence
    claim is made. The return value contains labels and binary merges.
    """
    epsilon = Fraction(epsilon)
    if epsilon < 0:
        raise ValueError("negative error budget")
    data = {key: Fraction(value) for key, value in distances.items()}
    tree = anchored_tree(taxa, data, anchor)
    if tree is None:
        return None
    labels, merges, _ = tree
    for left, right, height in merges:
        for child in (left, right):
            if child >= len(labels) and merges[child-len(labels)][2] - height <= 3*epsilon:
                return None
    return labels, merges
