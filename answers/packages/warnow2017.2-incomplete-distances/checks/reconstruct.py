"""Reference estimators. Keys of the distance dictionary are ordered taxon pairs."""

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


def anchored_topology(taxa, distances, anchor):
    """Return a dictionary of clades and merge heights, or None on disconnection."""
    rest = set(taxa) - {anchor}
    tips = {v: distances.get(pair(anchor, v)) for v in rest}
    if any(d is None for d in tips.values()):
        return None

    events = sorted(((tips[u]+tips[v]-d)/2, u, v)
                    for (u, v), d in distances.items() if u in rest and v in rest)
    roots = {v: v for v in rest}
    members = {v: {v} for v in rest}
    heights = {}

    def root(v):
        while roots[v] != v:
            roots[v] = roots[roots[v]]
            v = roots[v]
        return v

    for h, u, v in reversed(events):
        a, b = root(u), root(v)
        if a != b:
            if len(members[a]) < len(members[b]):
                a, b = b, a
            roots[b] = a
            members[a].update(members.pop(b))
            heights[frozenset(members[a])] = h
    return heights if len(members) == 1 else None
