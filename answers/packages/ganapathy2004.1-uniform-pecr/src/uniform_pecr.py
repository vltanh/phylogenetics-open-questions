"""Exact local patches for balls and spheres in unrooted binary tree space."""

from dataclasses import dataclass
from itertools import combinations
from math import comb


def edge(a, b):
    return (min(a, b), max(a, b))


def adjacency(edges):
    result = {}
    for a, b in edges:
        result.setdefault(a, set()).add(b)
        result.setdefault(b, set()).add(a)
    return result


def insert_leaf(edges, chosen_index, leaf, node):
    result = list(edges)
    a, b = result[chosen_index]
    result[chosen_index] = edge(a, node)
    result.extend((edge(b, node), edge(leaf, node)))
    return tuple(result)


def all_resolutions(leaves):
    """Enumeration for exact checks. Ports are labelled 0 through leaves-1."""
    level = [((0, leaves), (1, leaves), (2, leaves))]
    for leaf in range(3, leaves):
        level = [insert_leaf(t, i, leaf, leaves + leaf - 2)
                 for t in level for i in range(len(t))]
    return level


def uniform_resolution(leaves, rng):
    edges = ((0, leaves), (1, leaves), (2, leaves))
    for leaf in range(3, leaves):
        edges = insert_leaf(edges, rng.randrange(len(edges)), leaf, leaves + leaf - 2)
    return edges


def internal_splits(edges):
    adj = adjacency(edges)
    leaves = frozenset(v for v in adj if len(adj[v]) == 1)
    anchor = min(leaves)
    splits = set()
    for a, b in edges:
        if len(adj[a]) == 1 or len(adj[b]) == 1:
            continue
        stack = [(a, b)]
        part = set()
        while stack:
            v, parent = stack.pop()
            if v in leaves:
                part.add(v)
            else:
                stack.extend((neighbor, v) for neighbor in adj[v] if neighbor != parent)
        splits.add(leaves - part if anchor in part else frozenset(part))
    return frozenset(splits)


@dataclass(frozen=True)
class Component:
    vertices: tuple
    ports: tuple
    old_splits: frozenset


@dataclass(frozen=True)
class Patch:
    remove: frozenset
    add: frozenset

    def apply(self, edges):
        return (frozenset(edges) - self.remove) | self.add


@dataclass(frozen=True)
class Row:
    radius: int
    interacting: bool
    weight: int


class Sampler:
    def __init__(self, edges, radii):
        edges = tuple(edge(a, b) for a, b in edges)
        self.adj = adjacency(edges)
        if (len(edges) != len(set(edges)) or any(a == b for a, b in edges)
                or len(edges) != len(self.adj) - 1
                or any(len(neighbors) not in (1, 3) for neighbors in self.adj.values())):
            raise ValueError("the edges must describe an unrooted binary tree")
        pending = [next(iter(self.adj))]
        visited = set(pending)
        while pending:
            for neighbor in self.adj[pending.pop()] - visited:
                visited.add(neighbor)
                pending.append(neighbor)
        if len(visited) != len(self.adj):
            raise ValueError("the edges must describe a connected tree")
        self.internal = tuple((a, b) for a, b in edges
                              if len(self.adj[a]) == len(self.adj[b]) == 3)
        edge_index = {edge(a, b): i for i, (a, b) in enumerate(self.internal)}
        self.adjacent_pairs = tuple(
            tuple(sorted((edge_index[edge(v, a)], edge_index[edge(v, b)])))
            for v, neighbors in self.adj.items() if len(neighbors) == 3
            for a, b in combinations(neighbors, 2)
            if len(self.adj[a]) == len(self.adj[b]) == 3
        )
        radii = sorted(set(radii))
        m = len(self.internal)
        if not radii or radii[0] < 1 or radii[-1] > m:
            raise ValueError("choose radii from 1 through the number of internal edges")
        self.count = [1]
        for r in range(1, radii[-1] + 1):
            self.count.append((2 * r + 1) * self.count[-1])
        self.rows = []
        for r in radii:
            self.rows.append(Row(r, False, comb(m, r) * 2**r))
            if r > 1 and self.adjacent_pairs:
                weight = len(self.adjacent_pairs) * comb(m - 2, r - 2) * self.count[r]
                self.rows.append(Row(r, True, weight))
        self.total = sum(row.weight for row in self.rows)

    def components(self, indices):
        selected = adjacency(self.internal[i] for i in indices)
        remaining = set(selected)
        result = []
        while remaining:
            stack = [remaining.pop()]
            vertices = []
            while stack:
                v = stack.pop()
                vertices.append(v)
                for neighbor in selected[v]:
                    if neighbor in remaining:
                        remaining.remove(neighbor)
                        stack.append(neighbor)
            vertices.sort()
            ports = tuple(sorted((v, w) for v in vertices for w in self.adj[v]
                                 if w not in selected[v]))
            internal_id = {v: len(ports) + i for i, v in enumerate(vertices)}
            old_local = [(i, internal_id[v]) for i, (v, _) in enumerate(ports)]
            old_local.extend((internal_id[v], internal_id[w]) for v in vertices
                             for w in selected[v] if v < w)
            result.append(Component(tuple(vertices), ports, internal_splits(old_local)))
        return result

    def patch(self, indices, components, resolutions):
        remove = {edge(*self.internal[i]) for i in indices}
        add = set()
        replacements = {}
        for component, resolution in zip(components, resolutions, strict=True):
            ports = component.ports
            local_adj = adjacency(resolution)
            global_id = {len(ports) + i: v for i, v in enumerate(component.vertices)}
            for i, port in enumerate(ports):
                replacements[port] = global_id[next(iter(local_adj[i]))]
            add.update(edge(global_id[a], global_id[b]) for a, b in resolution
                       if a in global_id and b in global_id)
        for (old, other), new in replacements.items():
            remove.add(edge(old, other))
            add.add(edge(new, replacements.get((other, old), other)))
        return Patch(frozenset(remove), frozenset(add))

    def attempt(self, rng):
        ticket = rng.randrange(self.total)
        for row in self.rows:
            if ticket < row.weight:
                break
            ticket -= row.weight
        m = len(self.internal)
        r = row.radius
        if row.interacting:
            a, b = rng.choice(self.adjacent_pairs)
            compressed = rng.sample(range(m - 2), r - 2)
            rest = []
            for i in compressed:
                if i >= a:
                    i += 1
                if i >= b:
                    i += 1
                rest.append(i)
            indices = (a, b, *rest)
        else:
            indices = tuple(rng.sample(range(m), r))
        components = self.components(indices)
        if row.interacting:
            degrees = [len(c.ports) for c in components]
            resolutions = [uniform_resolution(leaves, rng) for leaves in degrees]
            # At the touched vertices, count the number of marked-pair choices.
            selected = adjacency(self.internal[i] for i in indices)
            marks = sum(comb(len(neighbors), 2) for neighbors in selected.values())
            resolution_count = 1
            for component, proposal in zip(components, resolutions, strict=True):
                if component.old_splits & internal_splits(proposal):
                    return None
                resolution_count *= self.count[len(component.vertices) - 1]
            if rng.randrange(marks * self.count[r]) >= resolution_count:
                return None
        else:
            if len(components) != r:
                return None
            resolutions = [rng.choice([t for t in all_resolutions(4)
                                       if not (internal_splits(t) & c.old_splits)])
                           for c in components]
        return self.patch(indices, components, resolutions)

    def sample(self, rng):
        while (patch := self.attempt(rng)) is None:
            continue
        return patch
