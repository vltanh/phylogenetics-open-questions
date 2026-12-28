#!/usr/bin/env python3
"""Exact cut reduction for regular affine indel openings."""

from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Edge:
    parent: int
    child: int
    insertion_length: int
    insertion_open: int
    deletion_length: int
    deletion_open: int


class UnsupportedOpening(Exception):
    pass


class InfeasibleAssignment(Exception):
    pass


def graph(edges):
    size = 1 + max(max(e.parent, e.child) for e in edges)
    adjacent = [[] for _ in range(size)]
    for e in edges:
        adjacent[e.parent].append(e.child)
        adjacent[e.child].append(e.parent)
    return adjacent


def hull(adjacent, present):
    if not present:
        return set()
    degree = list(map(len, adjacent))
    removed = set()
    pending = [v for v, d in enumerate(degree) if d <= 1 and v not in present]
    for v in pending:
        removed.add(v)
        for u in adjacent[v]:
            degree[u] -= 1
            if degree[u] == 1 and u not in present:
                pending.append(u)
    return set(range(len(adjacent))) - removed


def column_domains(adjacent, leaves, column, fixed):
    positive = {v for v, row in leaves.items() if row[column]}
    core = hull(adjacent, positive)
    if not core:
        if any(fixed.values()):
            raise InfeasibleAssignment()
        return [(0,)] * len(adjacent), [], core

    state = {v: row[column] for v, row in leaves.items()} | {v: 1 for v in core}
    for v, bit in fixed.items():
        if state.get(v, bit) != bit:
            raise InfeasibleAssignment()
        state[v] = bit
    order = list(core)
    seen = set(core)
    relations = []
    for u in order:
        for v in adjacent[u]:
            if v not in seen:
                seen.add(v)
                order.append(v)
                relations.append((u, v))
    for inside, outside in reversed(relations):
        if state.get(outside) == 1:
            if state.get(inside) == 0:
                raise InfeasibleAssignment()
            state[inside] = 1
    for inside, outside in relations:
        if state.get(inside) == 0:
            state[outside] = 0
    return [(state[v],) if v in state else (0, 1) for v in range(len(adjacent))], relations, core


def max_flow(residual, source, sink):
    flow = 0
    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, capacity in residual[u].items():
                if capacity > 0 and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return flow, set(parent)
        route = []
        v = sink
        while v != source:
            u = parent[v]
            route.append((u, v))
            v = u
        push = min(residual[u][v] for u, v in route)
        for u, v in route:
            residual[u][v] -= push
            residual[v][u] += push
        flow += push


class Network:
    source, sink = 0, 1

    def __init__(self, labels):
        self.residual = [defaultdict(int) for _ in range(labels+2)]
        self.hard = []
        self.total = 0
        self.encodings = defaultdict(int)

    def aux(self):
        self.residual.append(defaultdict(int))
        return len(self.residual)-1

    def add(self, u, v, cost):
        if cost and u != v:
            self.residual[u][v] += cost
            self.residual[v].setdefault(u, 0)
            self.total += cost

    def require(self, inside, outside):
        # Source-side outside implies source-side inside.
        self.hard.append((outside, inside))

    def force(self, node, bit):
        if bit:
            self.require(node, self.source)
        else:
            self.require(self.sink, node)

    def solve(self):
        capacity = self.total + 1
        for u, v in self.hard:
            self.add(u, v, capacity)
        return max_flow(self.residual, self.source, self.sink)


ANCHOR = (1, 1)
INSERT = (0, 1)
DELETE = (1, 0)


def add_opening(net, block, direction, charge):
    """Encode one direction's opening cost between two mandatory anchors."""
    if not charge or not block:
        return
    hits = [i for i, (_, allowed) in enumerate(block) if direction in allowed]
    if not hits:
        return

    # Delete columns that always act as neutral symbols for this direction.
    active = [column for column in block if direction in column[1] or ANCHOR in column[1]]
    if all(allowed <= {direction, ANCHOR} for _, allowed in active):
        absent_endpoint = direction.index(0)
        previous = net.source
        for nodes, allowed in active:
            if allowed == {direction}:
                current = net.sink
            elif allowed == {ANCHOR}:
                current = net.source
            else:
                current = nodes[absent_endpoint]
            net.add(previous, current, charge)
            previous = current
        net.encodings["runs"] += 1
        return

    if any(ANCHOR in block[i][1] for i in range(hits[0]+1, hits[-1])):
        raise UnsupportedOpening("optional anchor between possible hits")

    if any(block[i][1] == {direction} for i in hits):
        net.add(net.source, net.sink, charge)
        net.encodings["constant"] += 1
        return

    formulas = []
    for i in hits:
        nodes, allowed = block[i]
        literals = {sign: nodes[j] for sign in (0, 1) for j in (0, 1)
                    if all((s == direction) == (s[j] == sign) for s in allowed)}
        formulas.append(literals)
    signs = set.intersection(*(set(f) for f in formulas))
    if not signs:
        raise UnsupportedOpening("hits need mixed literals or two free endpoints")
    sign = max(signs)
    aux = net.aux()
    if sign:
        for literals in formulas:
            net.require(aux, literals[sign])
        net.add(aux, net.sink, charge)
    else:
        for literals in formulas:
            net.require(literals[sign], aux)
        net.add(net.source, aux, charge)
    net.encodings["or"] += 1


def solve_cut(edges, leaves, fixed=None):
    adjacent = graph(edges)
    L = len(next(iter(leaves.values())))
    size = len(adjacent)
    net = Network(size*L)
    by_column = defaultdict(dict)
    for (v, c), bit in (fixed or {}).items():
        by_column[c][v] = bit
    columns = []

    def node(v, c):
        return 2 + v*L + c

    for c in range(L):
        domains, relations, _ = column_domains(adjacent, leaves, c, by_column[c])
        for v, options in enumerate(domains):
            if len(options) == 1:
                net.force(node(v, c), options[0])
        for inside, outside in relations:
            net.require(node(inside, c), node(outside, c))
        columns.append((domains, set(relations)))

    for e in edges:
        u, v = e.parent, e.child
        block = []
        for c, (domains, relations) in enumerate(columns):
            u_node, v_node = node(u, c), node(v, c)
            net.add(v_node, u_node, e.insertion_length)
            net.add(u_node, v_node, e.deletion_length)
            allowed = {(x, y) for x in domains[u] for y in domains[v]
                       if ((u, v) not in relations or y <= x) and
                          ((v, u) not in relations or x <= y)}
            if allowed == {ANCHOR}:
                add_opening(net, block, INSERT, e.insertion_open)
                add_opening(net, block, DELETE, e.deletion_open)
                block = []
            else:
                block.append(((u_node, v_node), allowed))
        add_opening(net, block, INSERT, e.insertion_open)
        add_opening(net, block, DELETE, e.deletion_open)
    finite_capacity = net.total
    value, reachable = net.solve()
    if value > finite_capacity:
        raise InfeasibleAssignment()
    rows = tuple(tuple(int(node(u, c) in reachable) for c in range(L)) for u in range(size))
    return value, rows, dict(net.encodings)


def weighted_vertex_cover(adjacency, weights):
    """Minimum weight vertex cover on a forest by a two-state tree recursion."""
    seen = set()
    order = []
    roots = []
    children = [[] for _ in adjacency]
    for r in range(len(adjacency)):
        if r in seen:
            continue
        roots.append(r)
        seen.add(r)
        todo = [r]
        for u in todo:
            for v in adjacency[u]:
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
                    children[u].append(v)
        order.extend(todo)

    costs = [(0, 0)] * len(adjacency)
    for u in reversed(order):
        costs[u] = (sum(costs[v][1] for v in children[u]),
                    weights[u] + sum(min(costs[v]) for v in children[u]))
    selected = set()
    todo = [(r, False) for r in roots]
    for u, forced in todo:
        take = forced or costs[u][1] < costs[u][0]
        if take:
            selected.add(u)
        todo.extend((v, not take) for v in children[u])
    return selected


def forced_root_optimum(edges, leaves, root):
    adjacent = graph(edges)
    L = len(next(iter(leaves.values())))
    domains = []
    for c in range(L):
        column, _, core = column_domains(adjacent, leaves, c, {})
        if core and root not in core:
            raise ValueError("provided vertex is not forced present")
        domains.append(column)
    optional = [[c for c, column in enumerate(domains) if len(column[u]) == 2]
                for u in range(len(adjacent))]

    parent = {root: None}
    todo = [root]
    for u in todo:
        for v in adjacent[u]:
            if v not in parent:
                parent[v] = u
                todo.append(v)
    positive = [[] for _ in adjacent]
    for e in edges:
        u, v = e.parent, e.child
        open_cost = e.deletion_open if parent[v] == u else e.insertion_open
        if open_cost and optional[u] and optional[v]:
            positive[u].append(v)
            positive[v].append(u)
    cover = weighted_vertex_cover(positive, list(map(len, optional)))
    bits = [(v, c) for v in sorted(cover) for c in optional[v]]
    best = None
    for assignment in product((0, 1), repeat=len(bits)):
        try:
            result = solve_cut(edges, leaves, dict(zip(bits, assignment)))
        except InfeasibleAssignment:
            continue
        if best is None or result[0] < best[0]:
            best = result
    return best, cover, len(bits)


def affine_cost(edges, rows):
    """Original sentinel-to-sentinel count of nonempty directional events."""
    score = 0
    for e in edges:
        seen = set()
        for pair in zip(rows[e.parent], rows[e.child]):
            if pair == ANCHOR:
                seen.clear()
            elif pair == INSERT:
                score += e.insertion_length + (0 if pair in seen else e.insertion_open)
                seen.add(pair)
            elif pair == DELETE:
                score += e.deletion_length + (0 if pair in seen else e.deletion_open)
                seen.add(pair)
    return score
