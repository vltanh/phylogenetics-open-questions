"""Binary networks, degree checks and synthetic PPS instances."""

from dataclasses import dataclass


@dataclass
class Network:
    labels: list
    edges: list
    root: int = 0

    def add(self, *parents, label=None):
        vertex = len(self.labels)
        self.labels.append(label)
        self.edges.extend((parent, vertex) for parent in parents)
        return vertex


def topology(graph, *, tree_child=False):
    """Validate a binary network and return its parent and child lists."""
    n = len(graph.labels)
    if graph.root not in range(n) or len(graph.edges) != len(set(graph.edges)):
        raise ValueError("invalid root or repeated arc")
    parents, children = [[] for _ in range(n)], [[] for _ in range(n)]
    for u, v in graph.edges:
        if u not in range(n) or v not in range(n):
            raise ValueError("arc outside the network")
        children[u].append(v)
        parents[v].append(u)
    for v, label in enumerate(graph.labels):
        degrees = len(parents[v]), len(children[v])
        if v == graph.root:
            if degrees != (0, 0 if n == 1 else 2):
                raise ValueError("invalid root degrees")
        elif degrees not in ((1, 2), (2, 1), (1, 0)):
            raise ValueError("invalid degrees at a nonroot vertex")
        if bool(children[v]) != (label is None):
            raise ValueError("labels must be specified exactly at leaves")
        if tree_child and children[v] and all(len(parents[w]) == 2 for w in children[v]):
            raise ValueError("each internal vertex must have a single-parent child")
    remaining = list(map(len, parents))
    stack = [graph.root]
    while stack:
        for child in children[stack.pop()]:
            remaining[child] -= 1
            if remaining[child] == 0:
                stack.append(child)
    if any(remaining):
        raise ValueError("directed cycle")
    return parents, children


@dataclass(frozen=True)
class SpineExample:
    graph: Network
    spines: tuple
    hybrids: tuple


def alternating_spine(length):
    """Keep the continuation on the tree spine and all hybrid children as leaves."""
    if length < 1:
        raise ValueError("expected at least one gall")
    graph = Network([None], [])
    spine, hybrids = [], []
    s = graph.root
    for j in range(length):
        t = graph.add(s)
        h = graph.add(s, t)
        leaf = graph.add(h, label=1 - j % 2)
        spine.extend((s, t))
        hybrids.append((h, leaf))
        s = graph.add(t, label=0 if j + 1 == length else None)
    return SpineExample(graph, (tuple(spine),), tuple(hybrids))


def normal_spines(segments):
    """Three tree-only paths and six terminal-hybrid events per segment."""
    if segments < 1:
        raise ValueError("expected at least one segment")
    graph = Network([None], [])
    fork = graph.add(graph.root)
    endpoints = [graph.root, fork, fork]
    spines, hybrids = [[], [], []], []
    for _ in range(segments):
        for i, j in ((0, 1), (0, 2), (1, 2)):
            for state in (0, 1):
                for index in (i, j):
                    endpoints[index] = graph.add(endpoints[index])
                    spines[index].append(endpoints[index])
                hybrid = graph.add(endpoints[i], endpoints[j])
                hybrids.append((hybrid, graph.add(hybrid, label=state)))
    for tip in endpoints:
        graph.add(tip, label=0)
    return SpineExample(graph, tuple(tuple(path) for path in spines), tuple(hybrids))
