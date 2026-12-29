"""Cut-arc projection for asymmetric soft containment on rooted networks."""
from collections import deque
from dataclasses import dataclass
from itertools import product
from math import prod


@dataclass
class Network:
    root: int
    arcs: tuple[tuple[int, int], ...]
    labels: dict[int, int]

    def __post_init__(self):
        vertices = {self.root, *self.labels}
        for a, b in self.arcs:
            vertices.update((a, b))
        self.outgoing = {v: [] for v in vertices}
        self.parents = {v: [] for v in vertices}
        self.undirected = {v: [] for v in vertices}
        for a, b in self.arcs:
            self.outgoing[a].append(b)
            self.parents[b].append(a)
            self.undirected[a].append(b)
            self.undirected[b].append(a)
        indegree = {v: len(self.parents[v]) for v in vertices}
        queue = deque(v for v in vertices if indegree[v] == 0)
        self.order = []
        while queue:
            v = queue.popleft()
            self.order.append(v)
            for u in self.outgoing[v]:
                indegree[u] -= 1
                if indegree[u] == 0:
                    queue.append(u)
        if (
            not self.labels or len(self.order) != len(vertices) or self.order[0] != self.root
            or len(set(self.arcs)) != len(self.arcs)
            or any(not self.parents[v] for v in vertices if v != self.root)
            or len(self.outgoing[self.root]) != 1
            or set(self.labels) != {v for v in vertices if not self.outgoing[v]}
            or len(set(self.labels.values())) != len(self.labels)
            or any(
                (v != self.root and len(self.parents[v]) == 1 and len(self.outgoing[v]) == 1)
                or (len(self.parents[v]) >= 2 and len(self.outgoing[v]) != 1)
                for v in vertices
            )
        ):
            raise ValueError("Expected an RPN with a conventional root and single-labelled leaves.")
        self.reticulations = tuple(v for v in self.order if len(self.parents[v]) >= 2)

    def is_tree_child(self):
        return all(
            not children or any(len(self.parents[u]) == 1 for u in children)
            for children in self.outgoing.values()
        )

    def is_visible(self):
        for banned in self.reticulations:
            reached = {self.root}
            for v in self.order:
                if v != banned and any(u in reached for u in self.parents[v]):
                    reached.add(v)
            if self.labels.keys() <= reached:
                return False
        return True

    def is_binary_visible(self):
        return (
            all(len(self.parents[v]) <= 2 and len(self.outgoing[v]) <= 2 for v in self.order)
            and self.is_visible()
        )

    def switching_count(self):
        return prod(len(self.parents[v]) for v in self.reticulations)

    def switched_clusters(self, parents):
        result = {}
        for v in reversed(self.order):
            if v in self.labels:
                result[v] = frozenset([self.labels[v]])
            else:
                result[v] = frozenset().union(*(
                    result[u] for u in self.outgoing[v] if parents.get(u, v) == v
                ))
        return set(result.values()) - {frozenset()}


def exhaustive(network, requirements):
    """Small-instance oracle and residual-component solver. Return parents or None."""
    choices = (network.parents[v] for v in network.reticulations)
    for selected in product(*choices):
        parents = dict(zip(network.reticulations, selected))
        if requirements <= network.switched_clusters(parents):
            return parents
    return None


def directed_bridges(network):
    """Iterative low-link DFS, with the final undirected cut edges reoriented."""
    order = {network.root: 0}
    low = {network.root: 0}
    stack = [(network.root, None, iter(network.undirected[network.root]))]
    cut = set()
    while stack:
        v, parent, neighbors = stack[-1]
        u = next(neighbors, None)
        if u is None:
            stack.pop()
            if parent is not None:
                if low[v] > order[parent]:
                    cut.add(frozenset((v, parent)))
                low[parent] = min(low[parent], low[v])
        elif u not in order:
            order[u] = low[u] = len(order)
            stack.append((u, v, iter(network.undirected[u])))
        elif u != parent:
            low[v] = min(low[v], order[u])
    return {(v, u) for v, u in network.arcs if frozenset((v, u)) in cut}


class ComponentTree:
    def __init__(self, network):
        cut = directed_bridges(network)
        owner = {}
        next_piece = 0
        for root in network.order:
            if root in owner:
                continue
            owner[root] = next_piece
            stack = [root]
            while stack:
                v = stack.pop()
                for u in network.undirected[v]:
                    if (v, u) not in cut and (u, v) not in cut and u not in owner:
                        owner[u] = next_piece
                        stack.append(u)
            next_piece += 1

        skeleton = [[] for _ in range(next_piece + len(network.labels))]
        inputs = [None] * next_piece
        inputs[0] = network.root
        local_arcs = [[] for _ in range(next_piece)]
        local_labels = [{} for _ in range(next_piece)]
        fresh = max(network.order) + 1
        for a, b in network.arcs:
            i, j = owner[a], owner[b]
            if i == j:
                local_arcs[i].append((a, b))
            else:
                skeleton[i].append(j)
                inputs[j] = b
                local_arcs[i].append((a, fresh))
                local_labels[i][fresh] = j
                fresh += 1

        self.taxon_atom = {}
        for atom, (leaf, taxon) in enumerate(network.labels.items(), start=next_piece):
            piece = owner[leaf]
            local_labels[piece][leaf] = atom
            skeleton[piece].append(atom)
            self.taxon_atom[taxon] = atom

        self.networks = []
        for piece, inlet in enumerate(inputs):
            stem = network.root if piece == 0 else fresh
            if piece != 0:
                fresh += 1
                local_arcs[piece].append((stem, inlet))
            self.networks.append(Network(stem, tuple(local_arcs[piece]), local_labels[piece]))
        self.children = skeleton
        self._preprocess()

    def _preprocess(self):
        count = len(self.children)
        self.depth = [0] * count
        self.preorder = [0] * count
        self.leaf_count = [0] * count
        direct = [0] * count
        seen = []
        stack = [0]
        while stack:
            v = stack.pop()
            self.preorder[v] = len(seen)
            seen.append(v)
            for u in reversed(self.children[v]):
                self.depth[u] = self.depth[v] + 1
                direct[u] = v
                stack.append(u)
        for v in reversed(seen):
            self.leaf_count[v] = sum(self.leaf_count[u] for u in self.children[v]) or 1
        self.ancestor = [direct]
        for _ in range(1, count.bit_length()):
            prev = self.ancestor[-1]
            self.ancestor.append([prev[prev[v]] for v in range(count)])

    def lift(self, v, distance):
        bit = 0
        while distance:
            if distance & 1:
                v = self.ancestor[bit][v]
            bit += 1
            distance >>= 1
        return v

    def lca(self, a, b):
        if self.depth[a] < self.depth[b]:
            a, b = b, a
        a = self.lift(a, self.depth[a] - self.depth[b])
        if a == b:
            return a
        for layer in reversed(self.ancestor):
            if layer[a] != layer[b]:
                a, b = layer[a], layer[b]
        return self.ancestor[0][a]

    def project(self, clusters):
        """Return local requirements, or None when a cluster crosses a cut arc."""
        requirements = [set() for _ in self.networks]
        for cluster in clusters:
            if len(cluster) <= 1:
                continue
            atoms = [self.taxon_atom[t] for t in cluster]
            first = min(atoms, key=self.preorder.__getitem__)
            last = max(atoms, key=self.preorder.__getitem__)
            location = self.lca(first, last)
            counts = {}
            for atom in atoms:
                outlet = self.lift(atom, self.depth[atom] - self.depth[location] - 1)
                counts[outlet] = counts.get(outlet, 0) + 1
            if any(size != self.leaf_count[outlet] for outlet, size in counts.items()):
                return None
            if len(counts) < len(self.children[location]):
                requirements[location].add(frozenset(counts))
        return requirements


def solve(network, target_clusters, local_solver=exhaustive):
    """Combine local parent selections. Pass a faster exact solver for large pieces."""
    parts = ComponentTree(network)
    problems = parts.project(target_clusters)
    if problems is None:
        return None
    answer = {}
    for local, requirements in zip(parts.networks, problems, strict=True):
        if requirements:
            witness = local_solver(local, requirements)
            if witness is None:
                return None
        else:
            witness = {v: local.parents[v][0] for v in local.reticulations}
        answer.update(witness)
    return answer


def local_target(network, requirements):
    """Build the rooted local target as a network with no reticulations."""
    leaves = frozenset(network.labels.values())
    current = dict.fromkeys(leaves, 1)
    arcs = [(0, 1)]
    size = 2
    for cluster in sorted(requirements, key=len, reverse=True):
        if not 1 < len(cluster) < len(leaves):
            raise ValueError("Only proper nontrivial local clusters are required.")
        parents = {current[label] for label in cluster}
        if len(parents) != 1:
            raise ValueError("Local cluster requirements must be a hierarchy.")
        arcs.append((parents.pop(), size))
        for label in cluster:
            current[label] = size
        size += 1
    if len(leaves) == 1:
        return Network(0, ((0, 1),), {1: next(iter(leaves))})
    labels = {}
    for j, (label, parent) in enumerate(current.items(), start=size):
        arcs.append((parent, j))
        labels[j] = label
    return Network(0, tuple(arcs), labels)
