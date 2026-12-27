#!/usr/bin/env python3
"""Exact unit-cost parsimony refinement by per-character supports."""

from functools import cache
from itertools import product


@cache
def rooted_shapes(ports):
    """Enumerate non-plane rooted binary trees on distinct ports."""
    if len(ports) == 1:
        return ports
    first, *rest = ports
    shapes = []
    for choose in product((False, True), repeat=len(rest)):
        left = (first, *(port for port, use in zip(rest, choose) if use))
        right = tuple(port for port, use in zip(rest, choose) if not use)
        if right:
            for a, b in product(rooted_shapes(left), rooted_shapes(right)):
                shapes.append((a, b))
    return tuple(shapes)


@cache
def local_refinements(ports):
    """Store each unrooted resolver and its rooted view facing each port."""
    answers = []
    for shape in rooted_shapes(ports[1:]):
        edges = []

        def connect(tree, parent):
            if isinstance(tree, int):
                edges.append((parent, tree))
                return
            internal = -1 - len(edges)
            edges.append((parent, internal))
            for child in tree:
                connect(child, internal)

        connect(shape, ports[0])
        adjacency = {}
        for a, b in edges:
            adjacency.setdefault(a, []).append(b)
            adjacency.setdefault(b, []).append(a)

        def orient(node, parent):
            if node >= 0:
                return node
            return tuple(orient(child, node) for child in adjacency[node] if child != parent)

        views = {port: orient(adjacency[port][0], port) for port in ports}
        answers.append((tuple(edges), views))
    return tuple(answers)


def merge(left, right):
    left_cost, left_set = left
    right_cost, right_set = right
    common = left_set & right_set
    if common:
        return left_cost + right_cost, common
    return left_cost + right_cost + 1, left_set | right_set


def fitch(shape, messages):
    if isinstance(shape, int):
        return messages[shape]
    left, right = shape
    return merge(fitch(left, messages), fitch(right, messages))


class Scaffold:
    def __init__(self, edges):
        self.adj = {}
        for a, b in edges:
            if a < 0 or b < 0 or a == b or b in self.adj.get(a, ()):
                raise ValueError("Expected distinct undirected edges between nonnegative vertices")
            self.adj.setdefault(a, []).append(b)
            self.adj.setdefault(b, []).append(a)
        self.ports = {v: tuple(sorted(neighbors)) for v, neighbors in self.adj.items()}
        self.leaves = tuple(v for v in sorted(self.adj) if len(self.adj[v]) == 1)
        if len(self.leaves) < 3 or any(len(ports) == 2 for ports in self.ports.values()):
            raise ValueError("Expected at least three leaves and no degree-two vertices")
        self.root = self.leaves[0]
        self.parent = {self.root: None}
        self.order = [self.root]
        for v in self.order:
            for u in self.ports[v]:
                if u == self.parent[v]:
                    continue
                if u in self.parent:
                    raise ValueError("Scaffold has a cycle")
                self.parent[u] = v
                self.order.append(u)
        if len(self.order) != len(self.adj):
            raise ValueError("Scaffold is disconnected")
        self.resolvers = {
            v: local_refinements(ports) for v, ports in self.ports.items() if len(ports) >= 3
        }
        self.domains = {v: len(choices) for v, choices in self.resolvers.items() if len(choices) > 1}

    def leaf_masks(self, site):
        if len(site) != len(self.leaves) or any(state < 0 for state in site):
            raise ValueError("Expected one nonnegative state per leaf in sorted order")
        states = {value: i for i, value in enumerate(sorted(set(site)))}
        return {leaf: 1 << states[value] for leaf, value in zip(self.leaves, site)}

    def score(self, masks, resolutions):
        messages = {}
        for v in reversed(self.order[1:]):
            if v in masks:
                messages[v] = (0, masks[v])
            else:
                _, views = self.resolvers[v][resolutions.get(v, 0)]
                messages[v] = fitch(views[self.parent[v]], messages)
        return merge((0, masks[self.root]), messages[self.ports[self.root][0]])[0]

    def support(self, masks):
        reachable = {}

        def tuples_at(v, neighbors):
            for sets in product(*(reachable[u, v] for u in neighbors)):
                yield dict(zip(neighbors, ((0, mask) for mask in sets)))

        def send(v, u):
            if v in masks:
                reachable[v, u] = {masks[v]}
                return
            children = tuple(port for port in self.ports[v] if port != u)
            reachable[v, u] = {
                fitch(views[u], inputs)[1]
                for inputs in tuples_at(v, children)
                for _, views in self.resolvers[v]
            }

        for v in reversed(self.order[1:]):
            send(v, self.parent[v])
        support = []
        for v in self.order:
            ports = self.ports[v]
            if v in self.domains:
                root_port = ports[0]
                for inputs in tuples_at(v, ports):
                    costs = {
                        fitch((root_port, views[root_port]), inputs)[0]
                        for _, views in self.resolvers[v]
                    }
                    if len(costs) > 1:
                        support.append(v)
                        break
            for u in ports:
                if u != self.parent[v]:
                    send(v, u)
        return tuple(sorted(support))

    def refine(self, resolutions):
        """Return the edges of the chosen binary refinement."""
        next_internal = max(self.adj) + 1
        resulting_edges = []
        attachments = {}
        for v, choices in self.resolvers.items():
            edges, _ = choices[resolutions.get(v, 0)]
            label = {}
            for a, b in edges:
                for u in (a, b):
                    if u < 0 and u not in label:
                        label[u] = next_internal
                        next_internal += 1
                if a < 0 and b < 0:
                    resulting_edges.append((label[a], label[b]))
                elif a < 0:
                    attachments[v, b] = label[a]
                else:
                    attachments[v, a] = label[b]
        for v, ports in self.ports.items():
            for u in ports:
                if v < u:
                    resulting_edges.append((attachments.get((v, u), v), attachments.get((u, v), u)))
        return resulting_edges


def assignments(scope, domains):
    return product(*(range(domains[v]) for v in scope))


def eliminate(factors, domains):
    """Minimize a factor sum with exact backtracking and min-degree ordering."""
    factors = list(factors)
    remaining = set(domains)
    trace = []
    width = 0
    while remaining:
        neighborhoods = {v: set() for v in remaining}
        for scope, _ in factors:
            for v in scope:
                neighborhoods[v].update(u for u in scope if u != v)
        vertex = min(remaining, key=lambda v: (len(neighborhoods[v]), v))
        boundary = tuple(sorted(neighborhoods[vertex]))
        width = max(width, len(boundary))
        local = [(scope, table) for scope, table in factors if vertex in scope]
        factors = [(scope, table) for scope, table in factors if vertex not in scope]
        best_value, best_choice = {}, {}
        for values in assignments(boundary, domains):
            base = dict(zip(boundary, values))
            for x in range(domains[vertex]):
                base[vertex] = x
                score = sum(table[tuple(base[v] for v in scope)] for scope, table in local)
                if values not in best_value or score < best_value[values]:
                    best_value[values] = score
                    best_choice[values] = x
        trace.append((vertex, boundary, best_choice))
        factors.append((boundary, best_value))
        remaining.remove(vertex)

    resolutions = {}
    for vertex, boundary, best_choice in reversed(trace):
        resolutions[vertex] = best_choice[tuple(resolutions[v] for v in boundary)]
    return sum(table[()] for _, table in factors), resolutions, width


def optimize(scaffold, sites):
    factors = []
    for site in sites:
        masks = scaffold.leaf_masks(site)
        scope = scaffold.support(masks)
        factors.append((
            scope,
            {values: scaffold.score(masks, dict(zip(scope, values)))
             for values in assignments(scope, scaffold.domains)},
        ))
    score, resolutions, width = eliminate(factors, scaffold.domains)
    return {
        "score": score,
        "resolutions": resolutions,
        "induced_width": width,
        "supports": [scope for scope, _ in factors],
        "edges": scaffold.refine(resolutions),
    }


if __name__ == "__main__":
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=argparse.FileType("r"))
    args = parser.parse_args()
    data = json.load(args.input)
    print(json.dumps(optimize(Scaffold(data["edges"]), data["sites"]), indent=2))
