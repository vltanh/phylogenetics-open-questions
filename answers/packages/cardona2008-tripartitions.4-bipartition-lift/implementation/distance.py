"""Exact rooted arc-bipartition extensions for simple leaf-labelled DAGs."""

from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from itertools import permutations


@dataclass
class RootedDAG:
    arcs: frozenset
    labels: dict
    root: object
    order: list
    children: dict
    parents: dict
    clusters: dict

    @classmethod
    def from_arcs(cls, arcs, labels):
        """Use hashable vertices and a bijection from sink vertices to taxa."""
        arcs = frozenset(arcs)
        labels = dict(labels)
        vertices = set(labels) | {v for arc in arcs for v in arc}
        children = {v: set() for v in vertices}
        parents = {v: set() for v in vertices}
        for u, v in arcs:
            children[u].add(v)
            parents[v].add(u)
        roots = [v for v in vertices if not parents[v]]
        if len(roots) != 1:
            raise ValueError("Expected exactly one root")
        if not labels or len(set(labels.values())) != len(labels):
            raise ValueError("Expected distinct taxon labels")
        if {v for v in vertices if not children[v]} != set(labels):
            raise ValueError("Label exactly the sinks")
        (root,) = roots
        remaining = {v: len(parents[v]) for v in vertices}
        ready = deque([root])
        order = []
        while ready:
            v = ready.popleft()
            order.append(v)
            for child in children[v]:
                remaining[child] -= 1
                if not remaining[child]:
                    ready.append(child)
        if len(order) != len(vertices):
            raise ValueError("Expected an acyclic graph")
        clusters = {}
        for v in reversed(order):
            clusters[v] = (frozenset([labels[v]]) if v in labels else
                           frozenset().union(*(clusters[c] for c in children[v])))
        return cls(arcs, labels, root, order, children, parents, clusters)

    def cluster_multiplicities(self):
        counts = Counter()
        for v in self.order:
            if v != self.root:
                counts[self.clusters[v]] += len(self.parents[v])
        return counts

    def strict_clusters(self):
        dominators = {}
        for v in self.order:
            dominators[v] = ({v} if v == self.root else
                             {v} | set.intersection(*(dominators[p] for p in self.parents[v])))
        strict = {v: set() for v in self.order}
        for leaf, label in self.labels.items():
            for v in dominators[leaf]:
                strict[v].add(label)
        return {v: frozenset(support) for v, support in strict.items()}

    def profile_classes(self):
        strict = self.strict_clusters()
        classes = defaultdict(list)
        for v in self.order:
            classes[self.clusters[v], strict[v]].append(v)
        return classes


def isomorphic(first, second):
    if len(first.arcs) != len(second.arcs) or len(first.order) != len(second.order):
        return False
    left = first.profile_classes()
    right = second.profile_classes()
    if left.keys() != right.keys() or any(len(left[key]) != len(right[key]) for key in left):
        return False
    mapping = {}
    unfixed = []
    for key in left:
        if key[1] or len(left[key]) == 1:
            mapping.update(zip(left[key], right[key]))
        else:
            unfixed.append((left[key], right[key]))

    def matches():
        return (mapping[first.root] == second.root
                and all(mapping[v] in second.labels and second.labels[mapping[v]] == label
                        for v, label in first.labels.items())
                and all((mapping[u], mapping[v]) in second.arcs for u, v in first.arcs))

    if not unfixed:
        return matches()
    candidates = [permutations(unfixed[0][1])]
    while candidates:
        index = len(candidates) - 1
        order = next(candidates[-1], None)
        if order is None:
            candidates.pop()
            continue
        mapping.update(zip(unfixed[index][0], order))
        if index + 1 < len(unfixed):
            candidates.append(permutations(unfixed[index + 1][1]))
        elif matches():
            return True
    return False


def distance(first, second, *, use_multiplicities=False):
    """Compute the minimal lift or its capped arc-multiplicity variant."""
    if set(first.labels.values()) != set(second.labels.values()):
        raise ValueError("Expected a common taxon set")
    left = first.cluster_multiplicities()
    right = second.cluster_multiplicities()
    support_size = len(left.keys() ^ right.keys())
    if support_size:
        return support_size
    if use_multiplicities:
        difference = sum(abs(left[key] - right[key]) for key in left)
        if difference:
            return min(2, difference)
    return int(not isomorphic(first, second))
