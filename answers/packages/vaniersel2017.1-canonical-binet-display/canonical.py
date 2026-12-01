"""Canonical level-one display of partial binet observations. Labels must be hashable."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Leaf:
    name: object


@dataclass(frozen=True)
class Fork:
    children: frozenset


@dataclass(frozen=True)
class Gall:
    high: object
    low: object


def fork(nodes):
    children = frozenset(nodes)
    return next(iter(children)) if len(children) == 1 else Fork(children)


def gall_chain(nodes):
    tail = nodes[-1]
    for head in reversed(nodes[:-1]):
        tail = Gall(head, tail)
    return tail


def finish_order(graph):
    seen = set()
    order = []
    for root in graph:
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, iter(graph[root]))]
        while stack:
            top, neighbors = stack[-1]
            for vertex in neighbors:
                if vertex not in seen:
                    seen.add(vertex)
                    stack.append((vertex, iter(graph[vertex])))
                    break
            else:
                stack.pop()
                order.append(top)
    return order


def partition(graph, order):
    seen = set()
    blocks = []
    for root in order:
        if root in seen:
            continue
        seen.add(root)
        block = {root}
        stack = [root]
        while stack:
            fresh = graph[stack.pop()] - seen
            seen.update(fresh)
            block.update(fresh)
            stack.extend(fresh)
        blocks.append(frozenset(block))
    return blocks


def canonical(taxa, observations):
    """Return a triangle/fork graph expression, or None for incompatible data.

    Each input triple is ('T',x,y) or ('R',x,y), with y below the reticulation.
    """
    taxa = frozenset(taxa)
    if not taxa:
        raise ValueError("empty taxon set")
    observations = tuple(observations)
    used = set()
    for kind, x, y in observations:
        if kind not in ('T', 'R') or x == y or x not in taxa or y not in taxa:
            raise ValueError("invalid observation")
        pair = frozenset((x, y))
        if pair in used:
            raise ValueError("duplicate observation on a pair")
        used.add(pair)

    def visit(labels):
        if len(labels) == 1:
            return Leaf(next(iter(labels)))
        graph = {x: set() for x in labels}
        reverse = {x: set() for x in labels}
        oriented_neighbors = {x: set() for x in labels}
        for kind, x, y in observations:
            if x not in labels or y not in labels:
                continue
            graph[x].add(y)
            reverse[y].add(x)
            if kind == 'T':
                graph[y].add(x)
                reverse[x].add(y)
            else:
                oriented_neighbors[x].add(y)
                oriented_neighbors[y].add(x)
        blocks = partition(oriented_neighbors, labels)
        if len(blocks) > 1:
            return fork(visit(block) for block in blocks)
        components = partition(reverse, reversed(finish_order(graph)))
        if len(components) == 1:
            raise Incompatible
        # Kosaraju lists the condensation in topological order. Longest path
        # lengths from sources do not depend on the chosen traversal.
        index = {x: i for i, block in enumerate(components) for x in block}
        depths = [0] * len(components)
        for i, block in enumerate(components):
            for x in block:
                for y in graph[x]:
                    j = index[y]
                    if i != j:
                        depths[j] = max(depths[j], depths[i] + 1)
        layers = [[] for _ in range(max(depths) + 1)]
        for block, depth in zip(components, depths):
            layers[depth].append(visit(block))
        return gall_chain([fork(layer) for layer in layers])

    try:
        return visit(taxa)
    except Incompatible:
        return None


class Incompatible(Exception):
    pass


def digraph(expression):
    """Expand the display network to a root, adjacency dictionary and leaf map."""
    graph = {}
    leaf = {}

    def new(children):
        index = len(graph)
        graph[index] = set(children)
        return index

    def build(node):
        if isinstance(node, Leaf):
            index = new([])
            leaf[node.name] = index
            return index
        if isinstance(node, Fork):
            return new([build(child) for child in node.children])
        high, low = build(node.high), build(node.low)
        hybrid = new([low])
        side = new([high, hybrid])
        return new([side, hybrid])

    return build(expression), graph, leaf
