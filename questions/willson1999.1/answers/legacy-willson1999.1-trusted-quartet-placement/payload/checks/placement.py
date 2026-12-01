"""Place a taxon using trusted quartet queries in a known unrooted binary tree."""
from collections import defaultdict


def edge(a, b):
    return min(a,b), max(a,b)


def adjacency(edges):
    neighbors = defaultdict(list)
    for a,b in edges:
        neighbors[a].append(b)
        neighbors[b].append(a)
    return neighbors


def traversal(graph, root):
    parent = {root: None}
    order = [root]
    for v in order:
        for u in graph[v]:
            if u == parent[v]:
                continue
            if u in parent:
                raise ValueError("cycle")
            parent[u] = v
            order.append(u)
    if len(parent) != len(graph):
        raise ValueError("disconnected graph")
    return parent, order


class Placement:
    """Old vertices have integer IDs. ask(x,a,b,c) returns a,b or c paired with x."""

    def __init__(self, edges):
        self.edges = {edge(a,b) for a,b in edges}
        graph = adjacency(self.edges)
        if len(graph) < 4 or any(len(nbrs) not in (1,3) for nbrs in graph.values()):
            raise ValueError("an unrooted binary tree with at least three leaves is required")
        anchor = next(v for v in graph if len(graph[v]) == 1)
        parent, order = traversal(graph, anchor)
        below = {}
        for v in reversed(order):
            children = [u for u in graph[v] if u != parent[v]]
            below[v] = below[children[0]] if children else v
        self.representatives = {
            v: {u: anchor if u == parent[v] else below[u] for u in graph[v]}
            for v in graph if len(graph[v]) == 3
        }

    def place(self, taxon, ask):
        active = self.edges
        while len(active) > 1:
            graph = adjacency(active)
            parent, order = traversal(graph, next(iter(graph)))
            subtree = {v: 1 for v in order}
            for v in reversed(order[1:]):
                subtree[parent[v]] += subtree[v]
            # A child-side branch includes the connecting edge.
            def largest_branch(v):
                return max(len(order)-subtree[v] if u == parent[v] else subtree[u]
                           for u in graph[v])
            site = min((v for v in graph if len(graph[v]) > 1), key=largest_branch)
            choices = self.representatives[site]
            partner = ask(taxon, *choices.values())
            try:
                direction = next(u for u in choices if choices[u] == partner)
            except StopIteration as exc:
                raise ValueError("quartet oracle returned an unknown partner") from exc
            if direction not in graph[site]:
                raise ValueError("quartet answer contradicts previous answers")
            todo = [(site,direction)]
            branch = set()
            while todo:
                previous, v = todo.pop()
                branch.add(edge(previous,v))
                todo.extend((v,u) for u in graph[v] if u != previous)
            active = branch
        return next(iter(active))
