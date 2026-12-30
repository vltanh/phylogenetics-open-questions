"""Implicit supported-quartet weights for the existing fixed-scaffold score."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations
from math import comb


def rooted_order(edges):
    neighbors = {}
    for a, b in edges:
        neighbors.setdefault(a, []).append(b)
        neighbors.setdefault(b, []).append(a)
    root = next(iter(neighbors))
    parent = {root: None}
    order = []
    pending = [root]
    while pending:
        node = pending.pop()
        order.append(node)
        for child in neighbors[node]:
            if child == parent[node]:
                continue
            if child in parent:
                raise ValueError("original edges must form a tree")
            parent[child] = node
            pending.append(child)
    if len(order) != len(neighbors):
        raise ValueError("original tree must be connected")
    return root, parent, order


def add_bounds(first, second):
    if first is None:
        return second
    if second is None:
        return first
    return min(first[0], second[0]), max(first[1], second[1]), first[2]+second[2]


def interval(bounds):
    if bounds is not None and bounds[1]-bounds[0]+1 == bounds[2]:
        return bounds[0], bounds[1]
    return None


def mark_retained_edges(edges, root, children, species, order):
    """Mark a rooted scaffold edge iff either side is a side of an original split."""
    original_root, parent, original_order = rooted_order(edges)
    leaves = [node for node in original_order if node in species]
    if set(leaves) != set(species):
        raise ValueError("original tree and scaffold must have the same copies")
    index = {node: (i, i, 1) for i, node in enumerate(leaves)}
    original_down = dict(index)
    original_intervals = set()
    for node in reversed(original_order):
        if node == original_root:
            continue
        below = original_down.get(node)
        if below is None:
            raise ValueError("original tree has a leaf without a copy identifier")
        original_intervals.add(interval(below))
        above = parent[node]
        original_down[above] = add_bounds(original_down.get(above), below)
    if None in original_intervals:
        raise AssertionError("the original DFS should give intervals for all edge sides")

    down = {}
    for node in reversed(order):
        if node in children:
            a, b = children[node]
            down[node] = add_bounds(down[a], down[b])
        else:
            down[node] = index[node]

    up = {root: None}
    retained = {}
    detected = set()
    for node in order:
        if node != root:
            matches = {interval(up[node]), interval(down[node])} & original_intervals
            retained[node] = bool(matches)
            detected.update(matches)
        if node in children:
            a, b = children[node]
            up[a] = add_bounds(up[node], down[b])
            up[b] = add_bounds(up[node], down[a])
    if detected != original_intervals:
        raise ValueError("the scaffold must refine every original split")
    return retained


@dataclass(frozen=True)
class Side:
    labels: int
    # None marks a retained parent-to-child edge, giving a complete pair graph.
    groups: tuple | None
    overlap: tuple = ()

    def pair_counts(self, colors):
        """Count supported unordered pairs in the three diagonal and cross pools."""
        if self.groups is None:
            counts = [(self.labels & color).bit_count() for color in colors]
            return [[comb(counts[i],2) if i == j else counts[i]*counts[j]
                     for j in range(3)] for i in range(3)]
        counts = [[(group & color).bit_count() for color in colors]
                  for group in self.groups]
        pairs = [[0]*3 for _ in range(3)]
        for i in range(3):
            for j in range(i,3):
                if i == j:
                    result = sum(comb(c[i],2) for c in counts)
                    result += sum(counts[a][i]*counts[b][i] for a,b in self.overlap)
                else:
                    result = sum(c[i]*c[j] for c in counts)
                    result += sum(counts[a][i]*counts[b][j] + counts[b][i]*counts[a][j]
                                  for a,b in self.overlap)
                pairs[i][j] = pairs[j][i] = result
        return pairs


def side_frontier(child, labels, retained, children):
    if retained[child]:
        return Side(labels[child], None)

    membership = {}
    pending = [child]
    piece = 1
    while pending:
        node = pending.pop()
        if retained[node]:
            taxa = labels[node]
            while taxa:
                species_bit = taxa & -taxa
                membership[species_bit] = membership.get(species_bit, 0) | piece
                taxa -= species_bit
            piece <<= 1
        else:
            pending.extend(children.get(node, ()))

    groups = {}
    for bit, signature in membership.items():
        groups[signature] = groups.get(signature, 0) | bit
    signatures = list(groups)
    postings = defaultdict(list)
    for i, signature in enumerate(signatures):
        while signature:
            piece_bit = signature & -signature
            postings[piece_bit].append(i)
            signature -= piece_bit
    if sum(comb(len(group), 2) for group in postings.values()) <= comb(len(signatures), 2):
        overlap = tuple(sorted({pair for group in postings.values() for pair in combinations(group, 2)}))
    else:
        overlap = tuple((i, j) for j, s in enumerate(signatures) for i in range(j)
                        if s & signatures[i])
    return Side(labels[child], tuple(groups.values()), overlap)


@dataclass(frozen=True)
class Anchor:
    left: Side
    right: Side
    outside: int

    def weight(self, parts):
        left = [(self.left.labels & color).bit_count() for color in parts]
        right = [(self.right.labels & color).bit_count() for color in parts]
        outside = [(self.outside & color).bit_count() for color in parts]
        L = self.left.pair_counts(parts)
        R = self.right.pair_counts(parts)
        result = 0
        for i,(j,k) in enumerate(((1,2),(0,2),(0,1))):
            # Balanced. Assign the doubled candidate color to the left pair.
            result += L[i][i] * right[j]*right[k]
            result += (comb(left[i],2)-L[i][i]) * R[j][k]
            # Unbalanced. The doubled gene child must supply the edge witness.
            result += L[i][i] * (right[j]*outside[k] + right[k]*outside[j])
            result += R[i][i] * (left[j]*outside[k] + left[k]*outside[j])
        return result


class SupportedTripartitions:
    """Prepare once for a tagged binary scaffold, then score arbitrary search candidates."""

    def __init__(self, edges, root, children, species, speciations):
        self.species_bits = {label:1<<i for i,label in enumerate(dict.fromkeys(species.values()))}
        self.anchors = []
        self.retained = {}
        if len(self.species_bits) < 4:
            return
        order = []
        pending = [root]
        visited = set()
        while pending:
            node = pending.pop()
            if node in visited:
                raise ValueError("scaffold must be a rooted tree")
            visited.add(node)
            order.append(node)
            pending.extend(children.get(node, ()))
        if visited-set(children) != set(species) or not set(children) <= visited:
            raise ValueError("one species label is required for every scaffold leaf")
        retained = mark_retained_edges(edges, root, children, species, order)
        self.retained = retained
        labels = {}
        for node in reversed(order):
            if node in species:
                labels[node] = self.species_bits[species[node]]
            else:
                a,b = children[node]
                labels[node] = labels[a] | labels[b]

        spec = set(speciations)
        exterior = {root:0}
        for node in order:
            if node not in children:
                continue
            a,b = children[node]
            base = exterior[node]
            if node in spec:
                if labels[a] & labels[b]:
                    raise ValueError("children of a speciation must have disjoint species sets")
                exterior[a] = base | labels[b]
                exterior[b] = base | labels[a]
                if (labels[node] | base).bit_count() >= 4:
                    self.anchors.append(Anchor(side_frontier(a,labels,retained,children),
                                               side_frontier(b,labels,retained,children),base))
            else:
                exterior[a] = exterior[b] = base

    def color_masks(self, parts):
        masks = []
        for part in parts:
            mask = 0
            for name in part:
                mask |= self.species_bits.get(name, 0)
            masks.append(mask)
        return masks

    def tripartition_weight(self, parts):
        """Accept a three-part partition of the candidate species universe as iterables."""
        masks = self.color_masks(parts)
        if len(masks) != 3 or masks[0] & masks[1] or masks[0] & masks[2] or masks[1] & masks[2]:
            raise ValueError("candidate colors must be three disjoint species sets")
        if (masks[0] | masks[1] | masks[2]).bit_count() != len(self.species_bits):
            raise ValueError("candidate partition must cover the sampled species")
        return sum(anchor.weight(masks) for anchor in self.anchors)
