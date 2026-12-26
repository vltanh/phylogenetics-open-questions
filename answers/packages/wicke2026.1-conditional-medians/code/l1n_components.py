"""Exact component-profile scores and linear-time rooting on a fixed tree of blobs."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product


def circle_order(parts):
    """Canonical sequence, identifying rotations and reversals."""
    seq = tuple(parts)
    return min(
        candidate[i:] + candidate[:i]
        for candidate in (seq, seq[::-1]) for i in range(len(seq))
    )


class Scaffold:
    def __init__(self, edges, leaf_names, blobs):
        self.adjacent = {x: [] for edge in edges for x in edge}
        for a, b in edges:
            self.adjacent[a].append(b)
            self.adjacent[b].append(a)
        self.leaves = leaf_names
        self.blobs = tuple(blobs)
        self.root = next(iter(self.adjacent))
        self.parent, self.order = self.parents(self.root)
        if len(self.order) != len(self.adjacent) or len(edges) != len(self.order) - 1:
            raise ValueError("Expected a connected tree.")
        if set(self.leaves) != {v for v, adj in self.adjacent.items() if len(adj) == 1}:
            raise ValueError("Labels must occur exactly at leaves.")
        if len(set(self.leaves.values())) != len(self.leaves):
            raise ValueError("Taxon labels must be unique.")
        if any(len(self.adjacent[b]) < 3 for b in self.blobs):
            raise ValueError("Blob vertices need at least three blocks.")
        if any(len(adj) == 2 for adj in self.adjacent.values()):
            raise ValueError("Suppress degree-two scaffold vertices first.")
        self.label_mask = {v: 1 << j for j, v in enumerate(
            sorted(self.leaves, key=self.leaves.__getitem__)
        )}
        self.taxa = sum(self.label_mask.values())
        self.desc = dict.fromkeys(self.order, 0)
        for v in reversed(self.order):
            self.desc[v] |= self.label_mask.get(v, 0)
            parent = self.parent[v]
            if parent is not None:
                self.desc[parent] |= self.desc[v]

    def parents(self, root):
        parent = {root: None}
        order = [root]
        for v in order:
            for u in self.adjacent[v]:
                if u not in parent:
                    parent[u] = v
                    order.append(u)
        return parent, order

    def side(self, v, u):
        if self.parent[u] == v:
            return self.desc[u]
        if self.parent[v] != u:
            raise ValueError("The directed pair must be a scaffold edge.")
        return self.taxa ^ self.desc[v]

    def slots(self, blob):
        return {self.side(blob, u): u for u in self.adjacent[blob]}

    def parts(self, blob):
        return tuple(sorted(self.slots(blob)))

    def splits(self):
        result = set()
        for v, parent in self.parent.items():
            if parent is None or v in self.blobs or parent in self.blobs:
                continue
            sides = self.desc[v], self.taxa ^ self.desc[v]
            if min(s.bit_count() for s in sides) >= 2:
                result.add(min(sides))
        return frozenset(result)

    def features(self, orders, hybrid_blocks):
        return (
            frozenset(self.parts(b) for b in self.blobs),
            frozenset(circle_order(orders[b]) for b in self.blobs),
            frozenset(hybrid_blocks[b] for b in self.blobs),
            self.splits(),
        )

    def expanded_arcs(self, orders, hybrid_blocks, outgroup):
        """Construct a rooted level-1 witness from a feasible completion."""
        root_leaf = next(v for v, name in self.leaves.items() if name == outgroup)
        root = ("root",)
        parent, traversal = self.parents(root_leaf)
        anchors = {}
        arcs = []
        for b in self.blobs:
            slots = self.slots(b)
            order = tuple(orders[b])
            if len(order) != len(slots) or set(order) != set(slots):
                raise ValueError("Circular order must permute the blob's blocks.")
            entry = self.side(b, parent[b])
            hybrid = hybrid_blocks[b]
            if hybrid == entry or hybrid not in slots:
                raise ValueError("The chosen hybrid block must be below the blob.")
            for part, neighbor in slots.items():
                anchors[b, neighbor] = ("cycle", b, part)
            i, j = order.index(entry), order.index(hybrid)
            for step in (-1, 1):
                cursor = i
                while cursor != j:
                    after = (cursor + step) % len(order)
                    a = anchors[b, slots[order[cursor]]]
                    v = anchors[b, slots[order[after]]]
                    arcs.append((a, v))
                    cursor = after
        for v in traversal:
            if v == root_leaf:
                arcs.append((root, v))
                continue
            u = parent[v]
            src = root if u == root_leaf else anchors.get((u, v), u)
            arcs.append((src, anchors.get((v, u), v)))
        return root, tuple(arcs)


def plus(a, b):
    return tuple(x+y for x, y in zip(a, b))


def negate(vector):
    return tuple(-v for v in vector)


def score_vec(score, degree):
    return (score, score if degree >= 4 else 0, score if degree >= 5 else 0)


def fast_hybrids(scaffold, frequencies):
    """Exact leaf rooting via changes across edges, retaining native score priorities."""
    zero = (0, 0, 0)
    base = zero
    delta = {}
    choices = {}
    for b in scaffold.blobs:
        slots = scaffold.slots(b)
        degree = len(slots)
        def priority(part):
            return -frequencies.get(part, 0), part

        first = min(slots, key=priority)
        second = min((part for part in slots if part != first), key=priority)
        neighbor = slots[first]
        f1, f2 = frequencies.get(first, 0), frequencies.get(second, 0)
        loss = score_vec(f1-f2, degree)
        base = plus(base, score_vec(f1, degree))
        if scaffold.parent[b] == neighbor:
            base = plus(base, negate(loss))
        delta[b, neighbor] = negate(loss)
        choices[b] = first, second, neighbor
    scores = {scaffold.root: base}
    for v in scaffold.order[1:]:
        u = scaffold.parent[v]
        step = plus(delta.get((u, v), zero), negate(delta.get((v, u), zero)))
        scores[v] = plus(scores[u], step)
    leaf = min(scaffold.leaves, key=lambda v: (negate(scores[v]), scaffold.leaves[v]))
    path = set()
    v = leaf
    while v is not None:
        path.add(v)
        v = scaffold.parent[v]
    selected = {}
    for b, (first, second, neighbor) in choices.items():
        root_on_best_side = (
            b not in path if scaffold.parent[b] == neighbor else neighbor in path
        )
        selected[b] = second if root_on_best_side else first
    return scaffold.leaves[leaf], selected, scores[leaf]


def complete(scaffold, profile, outgroup=None):
    """Choose modal orders and compatible hybrid blocks on a supplied scaffold."""
    score = [Counter() for _ in range(4)]
    total_weight = 0
    for features, weight in profile:
        if weight < 0:
            raise ValueError("Profile weights must be nonnegative.")
        total_weight += weight
        for counts, items in zip(score, features, strict=True):
            for feature in items:
                counts[feature] += weight
    if total_weight <= 0:
        raise ValueError("Expected a positive total profile weight.")
    selected = {}
    for b in scaffold.blobs:
        candidates = [order for order in score[1] if tuple(sorted(order)) == scaffold.parts(b)]
        if not candidates:
            raise ValueError("Each retained blob needs at least one observed circle.")
        selected[b] = min(candidates, key=lambda order: (-score[1][order], order))
    if outgroup is None:
        outgroup, hybrid, _ = fast_hybrids(scaffold, score[2])
    else:
        leaf = next(v for v, name in scaffold.leaves.items() if name == outgroup)
        bit = scaffold.label_mask[leaf]
        hybrid = {
            b: min((part for part in scaffold.parts(b) if not part & bit),
                   key=lambda part: (-score[2][part], part))
            for b in scaffold.blobs
        }
    return outgroup, selected, hybrid, scaffold.features(selected, hybrid)


def distance(left, right, weights=(1, 1, 1, 1), jaccard=False):
    total = 0
    for a, b, w in zip(left, right, weights, strict=True):
        cost = len(a ^ b)
        if jaccard and (a or b):
            cost = Fraction(cost, len(a | b))
        total += w * cost
    return total


def objective(candidate, profile, weights=(1, 1, 1, 1), jaccard=False):
    return sum(weight * distance(candidate, item, weights, jaccard) for item, weight in profile)


def splits_compatible(a, b, taxa):
    return any(
        x & y == 0 for x, y in product((a, taxa ^ a), (b, taxa ^ b))
    )


def greedy_splits(profile, taxa, threshold=0):
    """Source's greedy scaffold rule restricted to tree-only inputs."""
    freq = Counter()
    total = sum(w for _, w in profile)
    for splits, weight in profile:
        for s in splits:
            freq[s] += weight
    selected = set()
    for split in sorted(freq, key=lambda k: (-freq[k], k)):
        if freq[split] > threshold * total and all(
            splits_compatible(split, s, taxa) for s in selected
        ):
            selected.add(split)
    return frozenset(selected)
