"""Mixed graph restriction and equality for the outgroup witnesses."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, permutations, product


def edge(a, b, directed=False):
    if directed or a < b:
        return a, b, directed
    return b, a, directed


def neighbors(edges):
    graph = defaultdict(list)
    for e in edges:
        a, b, _ = e
        graph[a].append((b, e))
        graph[b].append((a, e))
    return graph


def components_and_links(edges):
    graph = neighbors(edges)
    entered, low, links = {}, {}, set()

    def dfs(vertex, parent_edge=None):
        entered[vertex] = low[vertex] = len(entered)
        for other, e in graph[vertex]:
            if e == parent_edge:
                continue
            if other not in entered:
                dfs(other, e)
                if low[other] > entered[vertex]:
                    links.add(e)
                low[vertex] = min(low[vertex], low[other])
            else:
                low[vertex] = min(low[vertex], entered[other])

    for vertex in graph:
        if vertex not in entered:
            dfs(vertex)

    groups = []
    unused = set(graph)
    while unused:
        head = unused.pop()
        group = {head}
        stack = [head]
        while stack:
            vertex = stack.pop()
            for other, e in graph[vertex]:
                if other in unused and e not in links:
                    group.add(other)
                    unused.remove(other)
                    stack.append(other)
        boundary = [e for vertex in group for other, e in graph[vertex] if other not in group]
        groups.append((group, boundary))
    return groups, links


def simplify(edges, leaf_vertices):
    edges = set(edges)
    while True:
        # After parallel arcs coalesce, the surviving link is undirected:
        # its old head is no longer a reticulation and can be suppressed.
        indegree = Counter(b for _, b, directed in edges if directed)
        edges = {edge(a, b, directed and indegree[b] == 2) for a, b, directed in edges}
        graph = neighbors(edges)
        removable = None
        for vertex, incidents in graph.items():
            if vertex in leaf_vertices or len(incidents) != 2:
                continue
            (a, first), (b, second) = incidents
            direction1 = 0 if not first[2] else (1 if first[0] == a else -1)
            direction2 = 0 if not second[2] else (1 if second[0] == vertex else -1)
            if direction1 * direction2 == -1:
                continue
            removable = vertex, a, b, first, second, direction1 + direction2
            break
        if removable is not None:
            _, a, b, first, second, direction = removable
            edges.difference_update((first, second))
            if a != b:
                edges.add(edge(b, a, True) if direction < 0 else edge(a, b, direction > 0))
            continue
        groups, _ = components_and_links(edges)
        blob = next((group for group, boundary in groups if len(group) > 1 and len(boundary) == 2), None)
        if blob is None:
            return frozenset(edges)
        target = min(blob)
        edges = {edge(target if a in blob else a, target if b in blob else b, d)
                 for a, b, d in edges if not (a in blob and b in blob)}


@dataclass(frozen=True)
class Network:
    leaves: dict
    edges: frozenset

    @classmethod
    def load(cls, block):
        return cls(block["leaves"],
                   frozenset(edge(a, b, directed) for a, b, directed in block["edges"]))

    def dump(self):
        return {"leaves": self.leaves, "edges": sorted(self.edges)}

    def reticulation_count(self):
        indegree = Counter(b for _, b, directed in self.edges if directed)
        return sum(value >= 2 for value in indegree.values())

    def restricted(self, labels):
        kept = {name: self.leaves[name] for name in labels}
        graph = neighbors(self.edges)
        summed = set()

        def collect(current, target, seen, path, descended):
            if current == target:
                summed.update(path)
                return
            for other, e in graph[current]:
                if other in seen:
                    continue
                is_forward = e[2] and e[0] == current
                is_backward = e[2] and e[0] == other
                if is_backward and descended:
                    continue
                seen.add(other)
                path.append(e)
                collect(other, target, seen, path, descended or is_forward)
                path.pop()
                seen.remove(other)

        for a, b in combinations(kept.values(), 2):
            collect(a, b, {a}, [], False)
        return Network(kept, simplify(summed, set(kept.values())))

    def signature(self):
        """Canonicalize a bounded-size k-net, refining labeled vertex colors first."""
        graph = neighbors(self.edges)
        names = {vertex: label for label, vertex in self.leaves.items()}
        states = {v: (0, names[v]) if v in names else (1, "") for v in graph}

        def colors(values):
            ids = {value: i for i, value in enumerate(sorted(set(values.values())))}
            return {v: ids[code] for v, code in values.items()}

        partition = colors(states)
        while True:
            refined = {v: (c, tuple(sorted(
                ((0 if not e[2] else 1 if e[0] == v else 2), partition[w])
                for w, e in graph[v]))) for v, c in partition.items()}
            update = colors(refined)
            if update == partition:
                break
            partition = update
        groups = defaultdict(list)
        for v, c in partition.items():
            groups[c].append(v)

        def encode(order):
            renaming = {v: i for i, v in enumerate(v for part in order for v in part)}
            return tuple(sorted(edge(renaming[a], renaming[b], d) for a, b, d in self.edges))

        ordered_groups = [groups[k] for k in sorted(groups)]
        return tuple(sorted(self.leaves)), min(encode(order) for order in product(*map(permutations, ordered_groups)))
