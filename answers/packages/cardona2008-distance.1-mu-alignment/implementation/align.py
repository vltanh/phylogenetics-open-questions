"""Anchored path-multiplicity alignment for semi-binary TSTC networks."""

from collections import deque
from dataclasses import dataclass
import json


def topological_order(parents, children):
    remaining = {v: len(p) for v, p in parents.items()}
    queue = deque(v for v in parents if not remaining[v])
    order = []
    while queue:
        vertex = queue.popleft()
        order.append(vertex)
        for child in children[vertex]:
            remaining[child] -= 1
            if not remaining[child]:
                queue.append(child)
    if len(order) != len(parents):
        raise ValueError("The directed constraints have a cycle")
    return order


@dataclass
class Network:
    arcs: frozenset
    leaves: dict
    parents: dict
    children: dict
    root: object
    order: list

    @classmethod
    def from_arcs(cls, arcs, leaf_labels, *, check=True):
        """Take arcs and a mapping from leaf vertices to distinct labels."""
        arcs = frozenset(arcs)
        leaves = {label: v for v, label in leaf_labels.items()}
        if not leaves or len(leaves) != len(leaf_labels):
            raise ValueError("Expected a nonempty set of unique leaf labels")
        vertices = set(leaves.values()) | {v for arc in arcs for v in arc}
        parents = {v: set() for v in vertices}
        children = {v: set() for v in vertices}
        for u, v in arcs:
            children[u].add(v)
            parents[v].add(u)
        roots = [v for v, ps in parents.items() if not ps]
        if len(roots) != 1:
            raise ValueError("Expected one root")
        if set(leaves.values()) != {v for v, cs in children.items() if not cs}:
            raise ValueError("Label exactly the leaves")
        order = topological_order(parents, children)
        graph = cls(arcs, leaves, parents, children, roots[0], order)
        if check:
            graph.verify_class()
        return graph

    def is_hybrid(self, v):
        return len(self.parents[v]) == 2

    def verify_class(self):
        """Check the degree, tree-sibling and time conditions of the source."""
        owner = {v: v for v in self.order}

        def representative(v):
            while owner[v] != v:
                v = owner[v]
            return v

        for v in self.order:
            indegree = len(self.parents[v])
            outdegree = len(self.children[v])
            if indegree <= 1 and outdegree == 1:
                raise ValueError("Tree vertices cannot have outdegree one")
            if indegree <= 1:
                continue
            if indegree != 2 or outdegree != 1:
                raise ValueError("Hybrid vertices require indegree two and outdegree one")
            (child,) = self.children[v]
            if len(self.parents[child]) != 1:
                raise ValueError("A hybrid vertex must have a tree child")
            if not any(len(self.parents[sibling]) == 1
                       for p in self.parents[v] for sibling in self.children[p]):
                raise ValueError("A hybrid vertex must have a tree sibling")
            for p in self.parents[v]:
                owner[representative(p)] = representative(v)

        strict_children = {representative(v): set() for v in self.order}
        strict_parents = {v: set() for v in strict_children}
        for u, v in self.arcs:
            if not self.is_hybrid(v):
                a, b = representative(u), representative(v)
                strict_children[a].add(b)
                strict_parents[b].add(a)
        topological_order(strict_parents, strict_children)

    def mu(self, labels):
        label_index = {self.leaves[label]: i for i, label in enumerate(labels)}
        vectors = {}
        for v in reversed(self.order):
            if v in label_index:
                vectors[v] = tuple(int(i == label_index[v]) for i in range(len(labels)))
            else:
                vectors[v] = tuple(sum(vectors[c][i] for c in self.children[v])
                                   for i in range(len(labels)))
        return vectors

    def reduced(self, labels):
        """Apply the first labelled T, TR, H or HR reduction."""
        if len(self.leaves) <= 2:
            raise ValueError("Source reductions stop at the one- or two-leaf tree")
        for i in labels:
            if i not in self.leaves:
                continue
            x = self.leaves[i]
            (u,) = self.parents[x]
            for j in labels:
                if i == j or j not in self.leaves:
                    continue
                y = self.leaves[j]
                (v,) = self.parents[y]
                if u == v:
                    kind = "TR" if len(self.children[u]) == 2 else "T"
                    remove = (y, u) if kind == "TR" else (y,)
                    arcs = self.arcs - {(u, y)}
                    if kind == "TR":
                        (parent,) = self.parents[u]
                        arcs = (arcs - {(parent, u), (u, x)}) | {(parent, x)}
                    retained = {v: key for key, v in self.leaves.items() if key != j}
                    return (kind, i, j), remove, Network.from_arcs(arcs, retained)
                if self.is_hybrid(v) and u in self.parents[v]:
                    kind = "HR" if len(self.children[u]) == 2 else "H"
                    (other,) = self.parents[v] - {u}
                    arcs = (self.arcs - {(u, v), (other, v), (v, y)}) | {(other, y)}
                    remove = (v, u) if kind == "HR" else (v,)
                    if kind == "HR":
                        (parent,) = self.parents[u]
                        arcs = (arcs - {(parent, u), (u, x)}) | {(parent, x)}
                    return ((kind, i, j), remove,
                            Network.from_arcs(arcs, {v: key for key, v in self.leaves.items()}))
        raise ValueError("The labelled graph does not have a source reduction")


def minimum_assignment(costs):
    """Square linear assignment by shortest augmenting paths."""
    n = len(costs)
    if any(len(row) != n for row in costs):
        raise ValueError("Expected a square assignment matrix")
    row_potential = [0] * (n + 1)
    col_potential = [0] * (n + 1)
    assigned_row = [0] * (n + 1)
    previous = [0] * (n + 1)
    for row in range(1, n + 1):
        assigned_row[0] = row
        column = 0
        reached = [False] * (n + 1)
        slack = [None] * (n + 1)
        while True:
            reached[column] = True
            active = assigned_row[column]
            delta, new_column = None, None
            for candidate in range(1, n + 1):
                if reached[candidate]:
                    continue
                reduced = (costs[active - 1][candidate - 1]
                           - row_potential[active] - col_potential[candidate])
                if slack[candidate] is None or reduced < slack[candidate]:
                    slack[candidate] = reduced
                    previous[candidate] = column
                if delta is None or slack[candidate] < delta:
                    delta = slack[candidate]
                    new_column = candidate
            for candidate in range(n + 1):
                if reached[candidate]:
                    row_potential[assigned_row[candidate]] += delta
                    col_potential[candidate] -= delta
                else:
                    slack[candidate] -= delta
            column = new_column
            if not assigned_row[column]:
                break
        while column:
            earlier = previous[column]
            assigned_row[column] = assigned_row[earlier]
            column = earlier
    result = [0] * n
    for column, row in enumerate(assigned_row[1:]):
        result[row - 1] = column
    return result


def reduction_isomorphism(first, second, labels):
    start_first, start_second = first, second
    removed = []
    while len(first.leaves) > 2:
        operation, left, first = first.reduced(labels)
        other, right, second = second.reduced(labels)
        if operation != other:
            raise ValueError("Zero-score networks use different labelled reductions")
        removed.extend(zip(left, right))
    pairs = {first.root: second.root}
    pairs.update({v: second.leaves[key] for key, v in first.leaves.items()})
    pairs.update(removed)
    if ({(pairs[u], pairs[v]) for u, v in start_first.arcs} != start_second.arcs
            or len(pairs) != len(start_first.order)
            or len(set(pairs.values())) != len(start_second.order)):
        raise ValueError("The zero-score correspondence does not preserve the network")
    return pairs


def align(first, second, gap=1):
    """Return the optimal metric value and a partial vertex bijection."""
    if type(gap) is not int or gap < 1:
        raise ValueError("The gap cost must be a positive integer")
    if first.leaves.keys() != second.leaves.keys():
        raise ValueError("Expected a common taxon set")
    first.verify_class()
    second.verify_class()
    labels = tuple(first.leaves)
    left = first.mu(labels)
    right = second.mu(labels)

    def cost(u, v):
        return min(2 * gap, sum(abs(a - b) for a, b in zip(left[u], right[v])))

    fixed = {first.root: second.root}
    fixed.update({v: second.leaves[key] for key, v in first.leaves.items()})
    left_free = [v for v in first.order if v not in fixed]
    anchored_right = set(fixed.values())
    right_free = [v for v in second.order if v not in anchored_right]
    m, n = len(left_free), len(right_free)
    size = m + n
    primary = [[0] * size for _ in range(size)]
    matrix = [[0] * size for _ in range(size)]
    for i in range(size):
        for j in range(size):
            secondary = 0
            if i < m and j < n:
                u, v = left_free[i], right_free[j]
                value = cost(u, v)
                secondary = value < 2 * gap and first.is_hybrid(u) != second.is_hybrid(v)
            else:
                value = gap if i < m or j < n else 0
            primary[i][j] = value
            matrix[i][j] = (size + 1) * value + secondary
    assignment = minimum_assignment(matrix)
    score = cost(first.root, second.root) + sum(primary[i][j]
                                               for i, j in enumerate(assignment))
    if score == 0:
        return score, reduction_isomorphism(first, second, labels)
    pairs = dict(fixed)
    pairs.update({left_free[i]: right_free[j] for i, j in enumerate(assignment)
                  if i < m and j < n and primary[i][j] < 2 * gap})
    return score, pairs


def overlay(first, second, pairs):
    """Return vertex and arc occurrence flags for the common display."""
    if not pairs.keys() <= first.parents.keys() or not set(pairs.values()) <= second.parents.keys():
        raise ValueError("Alignment refers to an unknown vertex")
    if len(set(pairs.values())) != len(pairs):
        raise ValueError("Alignment pairs must be injective")
    if first.leaves.keys() != second.leaves.keys() or any(
        pairs.get(v) != second.leaves[label] for label, v in first.leaves.items()
    ) or pairs.get(first.root) != second.root:
        raise ValueError("Alignment must preserve the root and taxon labels")
    left_id = {v: i for i, v in enumerate(first.order)}
    right_id = {v: left_id[u] for u, v in pairs.items()}
    for v in second.order:
        if v not in right_id:
            right_id[v] = len(left_id) + len(right_id) - len(pairs)
    vertex_flags = {i: 1 for i in left_id.values()}
    for i in right_id.values():
        vertex_flags[i] = vertex_flags.get(i, 0) | 2
    arc_flags = {(left_id[u], left_id[v]): 1 for u, v in first.arcs}
    for u, v in second.arcs:
        edge = (right_id[u], right_id[v])
        arc_flags[edge] = arc_flags.get(edge, 0) | 2
    marks = {left_id[v]: key for key, v in first.leaves.items()}
    return vertex_flags, arc_flags, marks, left_id, right_id


def overlay_dot(first, second, pairs):
    vertices, arcs, marks, _, _ = overlay(first, second, pairs)
    colors = {1: "#215ca2", 2: "#ad4c1f", 3: "#303437"}
    lines = ["digraph Alignment {", "  graph [bgcolor=white];",
             "  node [fontname=Helvetica];"]
    for i, membership in sorted(vertices.items()):
        label = json.dumps(str(marks[i]) if i in marks else "", ensure_ascii=False)
        lines.append(f'  n{i} [label={label}, color="{colors[membership]}"];')
    for (u, v), membership in sorted(arcs.items()):
        lines.append(f'  n{u} -> n{v} [color="{colors[membership]}"];')
    return "\n".join([*lines, "}"]) + "\n"
