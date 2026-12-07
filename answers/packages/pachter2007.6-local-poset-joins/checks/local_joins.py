"""Column merges and exact order-only joins in a local alignment poset."""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from functools import cached_property
from itertools import combinations

Residue = tuple[int, int]
Column = tuple[Residue, ...]


class NotComponentForest(ValueError):
    """The candidate incidence graph is cyclic or has parallel connectors."""


@dataclass(frozen=True)
class Join:
    tail: int
    head: int
    weight: Fraction


@dataclass(frozen=True)
class LocalPoset:
    columns: tuple[Column, ...]
    arcs: frozenset[tuple[int, int]]

    @cached_property
    def successors(self):
        children = [[] for _ in self.columns]
        for u, v in sorted(self.arcs):
            children[u].append(v)
        return children

    @cached_property
    def topological(self):
        degree = [0] * len(self.columns)
        for _, v in self.arcs:
            degree[v] += 1
        queue = deque(u for u, d in enumerate(degree) if d == 0)
        result = []
        while queue:
            u = queue.popleft()
            result.append(u)
            for v in self.successors[u]:
                degree[v] -= 1
                if degree[v] == 0:
                    queue.append(v)
        if len(result) != len(self.columns):
            raise ValueError("The given order contains a cycle.")
        return result

    @cached_property
    def components(self):
        neighbors = [set(children) for children in self.successors]
        for u, v in self.arcs:
            neighbors[v].add(u)
        labels = [-1] * len(self.columns)
        label = 0
        for u in range(len(self.columns)):
            if labels[u] >= 0:
                continue
            labels[u] = label
            stack = [u]
            while stack:
                v = stack.pop()
                for w in neighbors[v]:
                    if labels[w] == -1:
                        labels[w] = label
                        stack.append(w)
            label += 1
        return tuple(labels)

    @cached_property
    def summaries(self):
        """Closed ancestor maxima, descendant minima, and internal reachability."""
        ancestors = [{} for _ in self.columns]
        descendants = [{} for _ in self.columns]
        for col, left, right in zip(self.columns, ancestors, descendants, strict=True):
            for row, pos in col:
                left[row] = max(pos, left.get(row, pos))
                right[row] = min(pos, right.get(row, pos))
        reachable = [{u} for u in range(len(self.columns))]
        for u in self.topological:
            for v in self.successors[u]:
                for row, pos in ancestors[u].items():
                    ancestors[v][row] = max(pos, ancestors[v].get(row, pos))
        for u in reversed(self.topological):
            for v in self.successors[u]:
                reachable[u].update(reachable[v])
                for row, pos in descendants[v].items():
                    descendants[u][row] = min(pos, descendants[u].get(row, pos))
        return ancestors, descendants, reachable

    def row_violation(self, tail, head):
        """Return a reversed-row witness for ancestor(tail) × descendant(head)."""
        ancestors, descendants, _ = self.summaries
        left, right = ancestors[tail], descendants[head]
        for row, i in left.items():
            if row in right and i >= right[row]:
                return row, i, right[row]
        return None


def try_join(poset, tail, head):
    if poset.components[tail] == poset.components[head]:
        return None
    if poset.row_violation(tail, head) is not None:
        return None
    return LocalPoset(poset.columns, poset.arcs | {(tail, head)})


def try_merge(poset, first, second):
    """Identify incomparable columns while preserving all previously strict orders."""
    u, v = sorted((first, second))
    _, _, reach = poset.summaries
    if v in reach[u] or u in reach[v]:
        return None
    if {r for r, _ in poset.columns[u]} & {r for r, _ in poset.columns[v]}:
        return None
    if poset.row_violation(u, v) is not None or poset.row_violation(v, u) is not None:
        return None
    columns = list(poset.columns)
    columns[u] = tuple(sorted(columns[u] + columns[v]))
    del columns[v]
    reindex = list(range(len(poset.columns)))
    reindex[v] = u
    for node in range(v + 1, len(reindex)):
        reindex[node] -= 1
    arcs = frozenset((reindex[a], reindex[b]) for a, b in poset.arcs)
    return LocalPoset(tuple(columns), arcs)


def merge_phase(poset, gains):
    """Apply positive-score merges, using the exact local column test."""
    while True:
        candidates = []
        for u, v in combinations(range(len(poset.columns)), 2):
            gain = sum(gains.get(tuple(sorted((x, y))), 0)
                       for x in poset.columns[u] for y in poset.columns[v])
            if gain > 0:
                candidates.append((-gain, u, v))
        for _, u, v in sorted(candidates):
            result = try_merge(poset, u, v)
            if result is not None:
                poset = result
                break
        else:
            return poset


def greedy_joins(poset, joins):
    retained = []
    for idx in sorted(range(len(joins)), key=lambda j: (-joins[j].weight, j)):
        candidate = joins[idx]
        joined = try_join(poset, candidate.tail, candidate.head)
        if joined is not None:
            poset = joined
            retained.append(idx)
    return tuple(retained), poset


def forest_obstructions(poset, joins):
    labels = poset.components
    count = 1 + max(labels, default=-1)
    children = [[] for _ in range(count)]
    # A union-find check detects parallel connectors and undirected cycles.
    parent = list(range(count))

    def root(u):
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u

    for idx, join in enumerate(joins):
        a, b = labels[join.tail], labels[join.head]
        ra, rb = root(a), root(b)
        if ra == rb:
            raise NotComponentForest("Expected one connector per edge of a component forest.")
        parent[rb] = ra
        children[a].append(idx)
    _, _, reach = poset.summaries
    demands = {}
    for start, first_edges in enumerate(children):
        for idx in first_edges:
            first = joins[idx]
            stack = [(labels[first.head], first.head, (idx,))]
            while stack:
                dest, entry, path = stack.pop()
                witness = poset.row_violation(first.tail, entry)
                if witness is not None:
                    demands[start, dest] = path, witness
                for next_idx in children[dest]:
                    next_join = joins[next_idx]
                    if next_join.tail in reach[entry]:
                        stack.append((labels[next_join.head], next_join.head, path + (next_idx,)))
    return count, demands


@dataclass
class ResidualArc:
    tail: int
    head: int
    capacity: Fraction
    cost: int


def min_cost_circulation(node_count, edges):
    """Exact cycle-canceling reference solver. Return flows and residual potentials."""
    arcs = []
    for u, v, capacity, cost in edges:
        arcs.extend((ResidualArc(u, v, capacity, cost), ResidualArc(v, u, Fraction(0), -cost)))
    while True:
        distance = [0] * node_count
        previous = [-1] * node_count
        for _ in range(node_count):
            last = -1
            for idx, arc in enumerate(arcs):
                new = distance[arc.tail] + arc.cost
                if arc.capacity > 0 and new < distance[arc.head]:
                    distance[arc.head] = new
                    previous[arc.head] = idx
                    last = arc.head
            if last < 0:
                break
        if node_count == 0 or last < 0:
            return tuple(arcs[i + 1].capacity for i in range(0, len(arcs), 2)), tuple(distance)
        for _ in range(node_count):
            last = arcs[previous[last]].tail
        vertex = last
        cycle = []
        while True:
            idx = previous[vertex]
            cycle.append(idx)
            vertex = arcs[idx].tail
            if vertex == last:
                break
        assert sum(arcs[idx].cost for idx in cycle) < 0
        flow = min(arcs[idx].capacity for idx in cycle)
        for idx in cycle:
            arcs[idx].capacity -= flow
            arcs[idx ^ 1].capacity += flow


@dataclass(frozen=True)
class ForestSolution:
    kept: tuple[int, ...]
    cut: tuple[int, ...]
    path_packing: tuple[tuple[tuple[int, ...], Fraction], ...]


def forest_joins(poset, joins):
    count, demands = forest_obstructions(poset, joins)
    costs = tuple(Fraction(join.weight) for join in joins)
    if any(w < 0 for w in costs):
        raise ValueError("Join weights must be nonnegative.")
    labels = poset.components
    edges = [(labels[j.tail], labels[j.head], w, 0) for j, w in zip(joins, costs, strict=True)]
    capacity = sum(costs) + 1
    edges.extend((b, a, capacity, -1) for a, b in demands)
    flows, potentials = min_cost_circulation(count, edges)
    cut = tuple(i for i, j in enumerate(joins) if potentials[labels[j.head]] > potentials[labels[j.tail]])
    kept = tuple(i for i in range(len(joins)) if i not in cut)
    packing = tuple((path, flow) for (path, _), flow in zip(demands.values(), flows[len(joins):], strict=True)
                    if flow > 0)
    assert sum(costs[i] for i in cut) == sum(flow for _, flow in packing)
    return ForestSolution(kept, cut, packing)


def local_anneal(initial, gains, order_evidence):
    """Merge first, then add weighted joins. Evidence endpoints are stable residue labels."""
    poset = merge_phase(initial, gains)
    index = {residue: col for col, residues in enumerate(poset.columns) for residue in residues}
    distinct = {}
    for tail, head, weight in order_evidence:
        u, v = index[tail], index[head]
        if weight > 0 and poset.components[u] != poset.components[v]:
            distinct[u, v] = distinct.get((u, v), 0) + weight
    joins = tuple(Join(u, v, Fraction(weight)) for (u, v), weight in distinct.items())
    try:
        retained = forest_joins(poset, joins).kept
    except NotComponentForest:
        return greedy_joins(poset, joins)[1]
    for i in retained:
        joined = try_join(poset, joins[i].tail, joins[i].head)
        assert joined is not None
        poset = joined
    return poset
