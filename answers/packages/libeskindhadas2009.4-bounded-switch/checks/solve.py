"""Bounded-switch GCRP on an undated host DAG and parasite tree."""

from collections import deque
from dataclasses import dataclass
from itertools import combinations, product


@dataclass(frozen=True)
class Placement:
    edge: tuple
    endpoint: bool


@dataclass(frozen=True)
class Switch:
    donor: tuple
    receiver: tuple
    endpoint: bool


def strict_order(vertices, inequalities, equalities):
    """Return integer dates, or None if equality and strict order conflict."""
    representative = {vertex: vertex for vertex in vertices}

    def root(vertex):
        trail = []
        while representative[vertex] != vertex:
            trail.append(vertex)
            vertex = representative[vertex]
        for item in trail:
            representative[item] = vertex
        return vertex

    for u, v in equalities:
        representative[root(u)] = root(v)
    adjacent = {root(v): set() for v in vertices}
    incoming = dict.fromkeys(adjacent, 0)
    for u, v in inequalities:
        u, v = root(u), root(v)
        if u == v:
            return None
        if v not in adjacent[u]:
            adjacent[u].add(v)
            incoming[v] += 1

    queue = deque(v for v, n in incoming.items() if n == 0)
    assigned = {}
    while queue:
        u = queue.popleft()
        assigned[u] = len(assigned) + 1
        for v in sorted(adjacent[u]):
            incoming[v] -= 1
            if incoming[v] == 0:
                queue.append(v)
    if len(assigned) != len(adjacent):
        return None
    return {v: assigned[root(v)] for v in vertices}


def distances(edges, vertices):
    outgoing = {u: [] for u in vertices}
    for u, v in edges:
        outgoing[u].append(v)
    result = {}
    for u in vertices:
        dist = {u: 0}
        queue = deque([u])
        while queue:
            v = queue.popleft()
            for w in outgoing[v]:
                if w not in dist:
                    dist[w] = dist[v] + 1
                    queue.append(w)
        result[u] = dist
    return outgoing, result


def h(u):
    return "host", u


def p(v):
    return "parasite", v


def signature_constraints(host_edges, paras_edges, signature):
    host_vertices = sorted(set(v for edge in host_edges for v in edge))
    parasite_vertices = sorted(set(v for edge in paras_edges for v in edge))
    _, descendant = distances(paras_edges, parasite_vertices)
    switch_parents = sorted({u for u, _ in signature})
    vertices = [h(v) for v in host_vertices] + [p(u) for u in switch_parents]
    strict = [(h(u), h(v)) for u, v in host_edges]
    equal = []
    for (u, _), switch in signature.items():
        a, b = switch.donor
        x, y = switch.receiver
        strict.extend([(h(a), p(u)), (p(u), h(b)), (h(x), p(u))])
        if switch.endpoint:
            equal.append((p(u), h(y)))
        else:
            strict.append((p(u), h(y)))
    strict.extend((p(u), p(v)) for u in switch_parents for v in switch_parents
                  if u != v and v in descendant[u])
    return vertices, strict, equal


def full_constraints(host_edges, paras_edges, signature, placement):
    # Build all chronological constraints without the reduced ancestry test.
    vertices = sorted({h(v) for edge in host_edges for v in edge}
                      | {p(v) for v in placement})
    strict = [(h(u), h(v)) for u, v in host_edges]
    strict.extend((p(u), p(v)) for u, v in paras_edges)
    equal = []
    for (u, _), switch in signature.items():
        x, y = switch.receiver
        strict.append((h(x), p(u)))
        if switch.endpoint:
            equal.append((p(u), h(y)))
        else:
            strict.append((p(u), h(y)))
    for u, image in placement.items():
        a, b = image.edge
        if image.endpoint:
            equal.append((p(u), h(b)))
        else:
            strict.extend([(h(a), p(u)), (p(u), h(b))])
    return vertices, strict, equal


class Instance:
    def __init__(self, host_edges, paras_edges, tip_map, costs):
        self.host_edges = tuple(host_edges)
        self.paras_edges = tuple(paras_edges)
        self.host = sorted(set(v for edge in host_edges for v in edge))
        self.parasites = sorted(set(v for edge in paras_edges for v in edge))
        self.host_children, self.dist = distances(self.host_edges, self.host)
        self.children, _ = distances(self.paras_edges, self.parasites)
        self.tip_map = tip_map
        self.costs = costs
        nonroots = {v for _, v in self.paras_edges}
        (self.root,) = (u for u in self.parasites if u not in nonroots)

        pending = [self.root]
        parents_first = []
        while pending:
            node = pending.pop()
            parents_first.append(node)
            pending.extend(self.children[node])
        self.postorder = tuple(reversed(parents_first))

    def loss(self, start, end):
        x, y = start.edge
        a, _ = end.edge
        if start.endpoint:
            return self.dist[y].get(a)
        if start.edge == end.edge:
            return 0
        distance = self.dist[y].get(a)
        return None if distance is None else distance + 1

    def candidate_placements(self, node, donor):
        if node in self.tip_map:
            return [Placement(edge, True) for edge in self.host_edges if edge[1] == self.tip_map[node]]
        if donor is not None:
            return [Placement(donor, False)]
        return [
            Placement(edge, at_endpoint)
            for edge in self.host_edges
            for at_endpoint in (False, True)
            if not at_endpoint or len(self.host_children[edge[1]]) > 1
        ]

    def child_cost(self, parent_image, child_image, switch):
        codiv, dup, paid_switch, lost = self.costs
        vertical = self.loss(parent_image, child_image)
        if switch is None:
            if vertical is None:
                return None
            return (codiv if parent_image.endpoint else dup) + lost * vertical
        if parent_image != Placement(switch.donor, False) or vertical is not None:
            return None
        switched = self.loss(Placement(switch.receiver, switch.endpoint), child_image)
        if switched is None:
            return None
        return dup + paid_switch + lost * switched

    def node_cost(self, node, image, images, signature):
        children = self.children[node]
        codiv, dup, paid_switch, lost = self.costs
        if children and all((node, child) in signature for child in children):
            return None
        costs = [self.child_cost(image, target, signature.get((node, child)))
                 for child, target in zip(children, images, strict=True)]
        if None in costs:
            return None
        if not children or not image.endpoint:
            return sum(costs)
        v = image.edge[1]
        ways = [
            [a for a in self.host_children[v]
             if (v, a) == dst.edge or dst.edge[0] in self.dist[a]]
            for dst in images
        ]
        if not any(len(set(path)) == len(path) for path in product(*ways)):
            return None
        # Match the source recurrence's separate shortest-path loss convention.
        return sum(costs) + lost * (len(self.host_children[v]) - len(children))

    def candidate_signatures(self, cap):
        option = [
            Switch(donor, receiver, endpoint)
            for donor in self.host_edges
            for receiver in self.host_edges
            if donor != receiver and receiver[0] not in self.dist[donor[1]]
            for endpoint in (False, True)
        ]
        for count in range(min(cap, len(self.paras_edges)) + 1):
            for chosen in combinations(self.paras_edges, count):
                if any(all((u, q) in chosen for q in self.children[u]) for u, _ in chosen):
                    continue
                for choices in product(option, repeat=count):
                    donors = {}
                    for (u, _), switch in zip(chosen, choices, strict=True):
                        if donors.setdefault(u, switch.donor) != switch.donor:
                            break
                    else:
                        yield dict(zip(chosen, choices, strict=True)), donors

    def local_optimum(self, signature, donors):
        table = {}
        back = {}
        for node in self.postorder:
            children = self.children[node]
            candidates = self.candidate_placements(node, donors.get(node))
            for image in candidates:
                best = None
                for images in product(*(table[child] for child in children)):
                    local = self.node_cost(node, image, images, signature)
                    if local is None:
                        continue
                    value = local + sum(table[child][value]
                                        for child, value in zip(children, images, strict=True))
                    if best is None or value < best:
                        best = value
                        back[node, image] = images
                if best is not None:
                    table.setdefault(node, {})[image] = best
            if node not in table:
                return None

        root_image = min(table[self.root], key=table[self.root].get)
        result = {}
        stack = [(self.root, root_image)]
        while stack:
            node, image = stack.pop()
            result[node] = image
            stack.extend(zip(self.children[node], back[node, image], strict=True))
        return table[self.root][root_image], result

    def solve(self, cap):
        if cap < 0:
            raise ValueError("a switch budget must be nonnegative")
        best = None
        for signature, donors in self.candidate_signatures(cap):
            if strict_order(*signature_constraints(self.host_edges, self.paras_edges, signature)) is None:
                continue
            trial = self.local_optimum(signature, donors)
            if trial is not None and (best is None or trial[0] < best[0]):
                cost, placement = trial
                dates = strict_order(*full_constraints(self.host_edges, self.paras_edges,
                                                       signature, placement))
                if dates is None:
                    raise AssertionError("an admissible signature must extend")
                best = cost, signature, placement, dates
        return best


def unrestricted_bounds(capped_cost, cap, degree, costs):
    """Return lower and upper bounds based on the exact capped optimum."""
    if cap < 0 or degree < 2 or any(cost < 0 for cost in costs):
        raise ValueError("the certificate needs nonnegative costs and degree at least two")
    _, duplicate, switch, _ = costs
    omitted = cap + 1
    switching_parents = (omitted + degree - 2) // (degree - 1)
    off_budget = omitted * (duplicate + switch) + switching_parents * duplicate
    return min(capped_cost, off_budget), capped_cost
