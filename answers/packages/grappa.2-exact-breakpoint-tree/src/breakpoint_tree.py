"""Exact minimum breakpoint labels on supplied trees of signed orders."""

from dataclasses import dataclass
from itertools import permutations, product


def reverse_complement(order):
    return tuple(-x for x in reversed(order))


def adjacency(a, b):
    """Unordered extremities linking consecutive signed entries."""
    return (min(a, -b), max(a, -b))


def adjacencies(order, circular):
    pairs = set(adjacency(a, b) for a, b in zip(order, order[1:]))
    if circular:
        pairs.add(adjacency(order[-1], order[0]))
    return frozenset(pairs)


def distance(first, second, circular):
    return len(adjacencies(first, circular) - adjacencies(second, circular))


@dataclass(frozen=True)
class Contraction:
    strips: tuple
    words: dict
    disagreements: int

    def expand(self, word):
        result = []
        for x in word:
            strip = self.strips[abs(x) - 1]
            result.extend(strip if x > 0 else reverse_complement(strip))
        return tuple(result)


def contract(leaves, circular):
    """Find common adjacencies and project each leaf to signed strips."""
    reference = next(iter(leaves.values()))
    ref_adjacencies = adjacencies(reference, circular)
    common = set(ref_adjacencies)
    for word in leaves.values():
        common.intersection_update(adjacencies(word, circular))
    disagreements = len(ref_adjacencies - common)
    if circular and disagreements:
        cut = next(j for j in range(len(reference))
                   if adjacency(reference[j - 1], reference[j]) not in common)
        reference = reference[cut:] + reference[:cut]
    strips = [[reference[0]]]
    for a, b in zip(reference, reference[1:]):
        if adjacency(a, b) not in common:
            strips.append([])
        strips[-1].append(b)
    representatives = {abs(s[0]): (j, s[0]) for j, s in enumerate(strips, 1)}
    words = {}
    for leaf, word in leaves.items():
        projected = []
        for x in word:
            if abs(x) in representatives:
                j, representative = representatives[abs(x)]
                projected.append(j if x == representative else -j)
        words[leaf] = tuple(projected)
    return Contraction(tuple(map(tuple, strips)), words, disagreements)


def states(m, circular):
    """Enumerate one representative per dihedral or reflection class."""
    for signs in product((1, -1), repeat=m - 1):
        tail = tuple(j * sign for j, sign in enumerate(signs, 2))
        if circular:
            for order in permutations(tail):
                yield (1, *order)
        else:
            yield from permutations((1, *tail))


def mask(order, circular):
    m = len(order)
    return sum(1 << ((m + a) * (2 * m + 1) + m + b)
               for a, b in adjacencies(order, circular))


def subsets(bits):
    sub = bits
    while sub:
        yield sub
        sub = (sub - 1) & bits
    yield 0


def subset_message(masks, costs, adjacency_count):
    """Return (minimum, witness state index) for every parent state."""
    table = {}
    for j, (child, cost) in enumerate(zip(masks, costs, strict=True)):
        candidate = (cost, j)
        for sub in subsets(child):
            current = table.get(sub)
            if current is None or candidate < current:
                table[sub] = candidate
    message = []
    for parent in masks:
        value, witness = min((table[sub][0] - sub.bit_count(), table[sub][1])
                             for sub in subsets(parent))
        message.append((adjacency_count + value, witness))
    return message


@dataclass(frozen=True)
class Solution:
    score: int
    labels: dict
    reduced_markers: int


def solve(edges, leaves, circular, budget=None):
    """Return an exact labeling, or None when a supplied budget is infeasible."""
    leaves = {v: tuple(word) for v, word in leaves.items()}
    if not leaves or not next(iter(leaves.values())):
        raise ValueError("supply nonempty leaf labels")
    reference = next(iter(leaves.values()))
    alphabet = {abs(x) for x in reference}
    if 0 in alphabet or any(len(word) != len(alphabet) or {abs(x) for x in word} != alphabet
                            for word in leaves.values()):
        raise ValueError("each marker must occur once in every leaf label")
    neighbors = {v: set() for v in leaves}
    edges = tuple(edges)
    for a, b in edges:
        if a == b or b in neighbors.get(a, ()):
            raise ValueError("the topology must be a tree")
        neighbors.setdefault(a, set()).add(b)
        neighbors.setdefault(b, set()).add(a)
    actual_leaves = {v for v, adj in neighbors.items() if len(adj) <= 1}
    if actual_leaves != set(leaves) or len(edges) != len(neighbors) - 1:
        raise ValueError("label every leaf of a supplied tree")
    root = next((v for v in neighbors if v not in leaves), next(iter(leaves)))
    parent = {root: None}
    order = [root]
    for v in order:
        for child in neighbors[v]:
            if child not in parent:
                parent[child] = v
                order.append(child)
    if len(order) != len(neighbors):
        raise ValueError("the topology must be connected")

    compression = contract(leaves, circular)
    if budget is not None and compression.disagreements > budget:
        return None
    m = len(compression.strips)
    orders = tuple(states(m, circular))
    masks = tuple(mask(x, circular) for x in orders)
    count = m if circular else m - 1

    totals = {v: [0] * len(orders) for v in order if v not in leaves}
    previous = {}
    for v in reversed(order[1:]):
        p = parent[v]
        if v in leaves:
            leaf_mask = mask(compression.words[v], circular)
            message = [(count - (x & leaf_mask).bit_count(), None) for x in masks]
        else:
            message = subset_message(masks, totals.pop(v), count)
        previous[v] = [j for _, j in message]
        if p in leaves:
            # The only tree with a leaf root and a child has exactly two vertices.
            score = distance(leaves[p], leaves[v], circular)
            return Solution(score, leaves, m) if budget is None or score <= budget else None
        for j, (cost, _) in enumerate(message):
            totals[p][j] += cost
    if root in leaves:
        return Solution(0, leaves, m)
    score, which = min((cost, j) for j, cost in enumerate(totals[root]))
    if budget is not None and score > budget:
        return None
    labels = dict(leaves)
    selected = {root: which}
    for v in order:
        if v in leaves:
            continue
        if v != root:
            selected[v] = previous[v][selected[parent[v]]]
        labels[v] = compression.expand(orders[selected[v]])
    return Solution(score, labels, m)
