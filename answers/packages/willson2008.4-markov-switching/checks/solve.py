"""Recover a base-normal network from exact identified HMM emissions and support."""

import json
import sys
from collections import deque
from fractions import Fraction
from itertools import combinations_with_replacement


class Tree:
    """A rooted unit-edge tree with possibly internal observed labels."""

    def __init__(self, root, arcs, labels):
        self.root = root
        self.arcs = set(arcs)
        self.labels = labels
        self.parent = {child: parent for parent, child in arcs}
        self.paths = {}
        self.descendants = {}
        for label, vertex in labels.items():
            path = [vertex]
            while path[-1] != root:
                path.append(self.parent[path[-1]])
            self.paths[label] = path
            for ancestor in path:
                self.descendants.setdefault(ancestor, set()).add(label)
        self.depth = {}
        for path in self.paths.values():
            self.depth.update((vertex, d) for d, vertex in enumerate(reversed(path)))

    def mrca_depth(self, a, b):
        return max(self.depth[v] for v in set(self.paths[a]) & set(self.paths[b]))

    def components(self, moving):
        fixed = Tree(self.root, self.arcs - {(self.parent[moving], moving)},
                     {a: v for a, v in self.labels.items()
                      if a not in self.descendants[moving]})
        moved = Tree(moving, self.arcs,
                     {a: self.labels[a] for a in self.descendants[moving]})
        return fixed, moved

    def keys(self):
        return {(depth, min(self.descendants[v])): v for v, depth in self.depth.items()}


def compressed_tree(root, labels, pair):
    """Recover sample and branching positions using powers of rho, avoiding logarithms."""
    def correlation(a, b):
        return Fraction(1) if a == b else pair[min(a, b), max(a, b)]

    def ancestor_power(a, b):
        return correlation(root, a) * correlation(root, b) / correlation(a, b)

    arcs, vertices, samples = set(), set(), {}
    for a in labels:
        powers = sorted({ancestor_power(a, b) for b in labels}, reverse=True)
        path = [(power, min(b for b in labels if ancestor_power(a, b) <= power))
                for power in powers]
        samples[a] = path[-1]
        arcs.update(zip(path, path[1:]))
        vertices.update(path)
    indices = {key: i for i, key in enumerate(sorted(vertices, reverse=True))}
    weighted = {(indices[u], indices[v]): v[0] / u[0] for u, v in arcs}
    return weighted, {a: indices[key] for a, key in samples.items()}


def expand(root, weighted, samples, unit):
    arcs = set()
    next_vertex = len(weighted) + 1
    for (u, v), weight in sorted(weighted.items()):
        while weight < unit:
            arcs.add((u, next_vertex))
            u, next_vertex = next_vertex, next_vertex + 1
            weight /= unit
        if weight != unit:
            raise ValueError("compressed edge length is not an integer multiple of the unit")
        arcs.add((u, v))
    return Tree(samples[root], arcs, samples)


def adjacent_map(first, second):
    """Identify the cut clade by the two signs in each MRCA-depth row."""
    labels = first.labels
    inside = set()
    for a in labels:
        diffs = {second.mrca_depth(a, b) - first.mrca_depth(a, b) for b in labels}
        if min(diffs) < 0 < max(diffs):
            inside.add(a)
    if not inside:
        raise ValueError("adjacent switches have no moved sample set")
    cuts = [min((v for v, desc in tree.descendants.items() if desc == inside),
                key=tree.depth.__getitem__) for tree in (first, second)]
    mapping = {}
    for left, right in zip(first.components(cuts[0]), second.components(cuts[1])):
        left_keys, right_keys = left.keys(), right.keys()
        if left_keys.keys() != right_keys.keys():
            raise ValueError("cut components do not match")
        mapping.update((vertex, right_keys[key]) for key, vertex in left_keys.items())
    return mapping


def reconstruct(root, labels, emissions, transition_edges):
    labels = sorted(labels)
    expected = {(a, b) for a, b in combinations_with_replacement(labels, 2) if a != b}
    if len(labels) != len(set(labels)) or root not in labels:
        raise ValueError("sample labels must be distinct and include the root")
    if not emissions or any(set(pair) != expected for pair in emissions):
        raise ValueError("each state needs all distinct-sample pair correlations")
    if any(not 0 < value < 1 for pair in emissions for value in pair.values()):
        raise ValueError("distinct-sample correlations must be in (0, 1)")
    skeletons = [compressed_tree(root, labels, pair) for pair in emissions]
    unit = max((weight for arcs, _ in skeletons for weight in arcs.values()), default=None)
    if unit is not None and not 0 < unit < 1:
        raise ValueError("edge ratios must be in (0, 1)")
    trees = [expand(root, arcs, samples, unit) for arcs, samples in skeletons]
    neighbors = [set() for _ in trees]
    for i, j in transition_edges:
        if not (0 <= i < len(trees) and 0 <= j < len(trees)):
            raise ValueError("transition indices must name emission states")
        if i != j:
            neighbors[i].add(j)
            neighbors[j].add(i)

    reference = {0: {v: v for v in trees[0].depth}}
    queue = deque([0])
    while queue:
        i = queue.popleft()
        for j in sorted(neighbors[i]):
            forward = adjacent_map(trees[i], trees[j])
            coordinates = {v: reference[i][u] for u, v in forward.items()}
            if j in reference:
                if reference[j] != coordinates:
                    raise ValueError("inconsistent adjacent vertex correspondences")
            else:
                reference[j] = coordinates
                queue.append(j)
    if len(reference) != len(trees):
        raise ValueError("transition support is disconnected")
    arcs = {(reference[i][u], reference[i][v])
            for i, tree in enumerate(trees) for u, v in tree.arcs}
    return unit, TreeNetwork(trees[0].root, arcs, trees[0].labels)


class TreeNetwork:
    """Directed network with integer vertex names and a map of observed labels."""

    def __init__(self, root, arcs, labels):
        self.root, self.arcs, self.labels = root, arcs, labels

    def to_json(self):
        return {"root": self.root, "arcs": sorted(self.arcs), "labels": self.labels}


if __name__ == "__main__":
    data = json.load(sys.stdin)
    states = [{tuple(sorted((a, b))): Fraction(value) for a, b, value in state}
              for state in data["emissions"]]
    unit, result = reconstruct(data["root"], data["labels"], states, data["transition_edges"])
    print(json.dumps({"fidelity_squared": str(unit) if unit is not None else None,
                      **result.to_json()}, indent=2))
