"""Recover the bridge decomposition from the complete induced trinet table."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations
from math import comb


@dataclass
class Network:
    root: int
    arcs: set[tuple[int, int]]
    leaves: dict[str, int]

    @property
    def vertices(self):
        return {self.root} | set(self.leaves.values()) | {
            vertex for arc in self.arcs for vertex in arc
        }


def adjacency(arcs):
    children = defaultdict(set)
    parents = defaultdict(set)
    for parent, child in arcs:
        children[parent].add(child)
        parents[child].add(parent)
    return children, parents


def reach(neighbors, starts):
    reached = set(starts)
    pending = list(reached)
    while pending:
        for vertex in neighbors[pending.pop()] - reached:
            reached.add(vertex)
            pending.append(vertex)
    return reached


def normalize(root, arcs, leaves):
    arcs = set(arcs)
    children, parents = adjacency(arcs)
    pending = set(children)
    while pending:
        vertex = pending.pop()
        if len(children[vertex]) != 1:
            continue
        child, = children[vertex]
        if vertex == root:
            root = child
            parents[child].remove(vertex)
            arcs.remove((vertex, child))
            children[vertex].clear()
            pending.add(child)
        elif len(parents[vertex]) == 1:
            parent, = parents[vertex]
            children[parent].remove(vertex)
            parents[child].remove(vertex)
            children[vertex].clear()
            parents[vertex].clear()
            arcs.difference_update(((parent, vertex), (vertex, child)))
            children[parent].add(child)
            parents[child].add(parent)
            arcs.add((parent, child))
            pending.update((parent, child))
    return Network(root, arcs, dict(leaves))


def lowest_stable_ancestor(network, labels):
    children, parents = adjacency(network.arcs)
    remaining = {vertex: len(parents[vertex]) for vertex in network.vertices}
    order = [network.root]
    dominators = {network.root: {network.root}}
    for vertex in order:
        for child in children[vertex]:
            remaining[child] -= 1
            if remaining[child] == 0:
                dominators[child] = {child} | set.intersection(
                    *(dominators[parent] for parent in parents[child])
                )
                order.append(child)
    shared = set.intersection(*(dominators[network.leaves[label]] for label in labels))
    return max(shared, key=lambda vertex: len(dominators[vertex]))


def project(network, labels, root=None):
    labels = frozenset(labels)
    if root is None:
        root = lowest_stable_ancestor(network, labels)
    children, parents = adjacency(network.arcs)
    leaves = {label: network.leaves[label] for label in labels}
    vertices = reach(children, [root]) & reach(parents, leaves.values())
    arcs = {(u, v) for u, v in network.arcs if u in vertices and v in vertices}
    return normalize(root, arcs, leaves)


@dataclass
class Block:
    root: int
    arcs: set[tuple[int, int]]
    exits: list[tuple[int, int]]
    labels: frozenset[str]


def blocks(network):
    """Index components formed by deleting the bridges by their entry vertices."""
    undirected = defaultdict(set)
    for u, v in network.arcs:
        undirected[u].add(v)
        undirected[v].add(u)
    bridges = set()
    for u, v in network.arcs:
        undirected[u].remove(v)
        undirected[v].remove(u)
        if v not in reach(undirected, [u]):
            bridges.add((u, v))
        undirected[u].add(v)
        undirected[v].add(u)
    for u, v in bridges:
        undirected[u].remove(v)
        undirected[v].remove(u)

    roots = {network.root} | {v for _, v in bridges}
    owner = {
        vertex: root for root in roots for vertex in reach(undirected, [root])
    }
    result = {
        root: Block(root, set(), [], frozenset()) for root in roots
    }
    for u, v in network.arcs - bridges:
        result[owner[u]].arcs.add((u, v))
    for u, v in bridges:
        result[owner[u]].exits.append((u, v))

    order = [network.root]
    for root in order:
        order.extend(v for _, v in result[root].exits)
    leaf_by_vertex = {vertex: label for label, vertex in network.leaves.items()}
    for root in reversed(order):
        block = result[root]
        if root in leaf_by_vertex:
            block.labels = frozenset([leaf_by_vertex[root]])
        else:
            block.labels = frozenset().union(*(result[v].labels for _, v in block.exits))
    return result


def chains(partition):
    """List the unary components for each cluster in root-to-leaf order."""
    below = {v for block in partition.values() for _, v in block.exits}
    same_label_child = {
        v for block in partition.values() for _, v in block.exits
        if partition[v].labels == block.labels
    }
    result = {}
    for root in below - same_label_child:
        current = partition[root]
        sequence = []
        while len(current.exits) == 1:
            sequence.append(current)
            current = partition[current.exits[0][1]]
        result[current.labels] = sequence
    return result


def hierarchy(labels, trinet_shapes):
    """Elementary pair closure using the published three-leaf cut-arc test."""
    rules = defaultdict(set)
    for triple, shape in trinet_shapes.items():
        observed = set(shape)
        for omitted in triple:
            pair = triple - {omitted}
            if pair not in observed:
                rules[pair].add(omitted)
    result = {frozenset([label]) for label in labels}
    for first, second in combinations(sorted(labels), 2):
        closed = {first, second}
        pending = [first, second]
        while pending:
            new_label = pending.pop()
            for partner in tuple(closed - {new_label}):
                additions = rules[frozenset([new_label, partner])] - closed
                closed.update(additions)
                pending.extend(additions)
        result.add(frozenset(closed))
    return result


def children_of_hierarchy(clusters):
    children = defaultdict(list)
    for cluster in clusters:
        larger = [other for other in clusters if cluster < other]
        if larger:
            children[min(larger, key=len)].append(cluster)
    return children


def local_shape(partition, labels, unary):
    """Remove the certified downstream one-leaf suffix at each selected exit."""
    graph, graph_chains = partition
    arcs = set(graph.arcs)
    leaves = dict(graph.leaves)
    children, _ = adjacency(graph.arcs)
    for label, cluster in labels.items():
        length = unary[cluster, label]
        if length:
            suffix = graph_chains[frozenset([label])]
            entry = suffix[-length].root
            removed = reach(children, [entry]) - {entry}
            arcs = {(u, v) for u, v in arcs if u not in removed and v not in removed}
            leaves[label] = entry
    return Network(graph.root, arcs, leaves)


def decompose(trinets):
    """Return hierarchy, unary chains and local restrictions, keyed by actual clusters.

    The input maps three-element frozensets of leaf names to normalized graphs.
    Its contract is that it is the complete induced table of a recoverable binary
    network. Arbitrary incomplete or inconsistent input is outside this contract.
    """
    labels = frozenset().union(*trinets)
    if len(labels) < 3 or len(trinets) != comb(len(labels), 3):
        raise ValueError("a complete table on at least three labels is required")
    observations = {triple: chains(blocks(graph)) for triple, graph in trinets.items()}
    clusters = hierarchy(labels, observations)
    children = children_of_hierarchy(clusters)

    unary = {}
    suffix_lengths = {}
    for cluster in clusters - {labels}:
        selected_count = min(len(cluster), 2)
        traces = [
            (triple, triple & cluster) for triple in trinets
            if len(triple & cluster) == selected_count
        ]
        shortest = min(
            (observations[triple][inside] for triple, inside in traces), key=len
        )
        # Record each unary shape without its incoming cut arc. Its unique exit
        # gets the same synthetic label in independently numbered components.
        unary[cluster] = [
            Network(block.root, block.arcs | set(block.exits), {"*": block.exits[0][1]})
            for block in shortest
        ]

        for label in cluster:
            largest = 0
            if selected_count == 2:
                for triple, inside in traces:
                    if label in inside:
                        trinet = trinets[triple]
                        ancestor = lowest_stable_ancestor(trinet, inside)
                        one_leaf = project(trinet, [label], ancestor)
                        largest = max(largest, sum(bool(b.arcs) for b in blocks(one_leaf).values()))
            suffix_lengths[cluster, label] = len(shortest) + largest

    local = {}
    for cluster, subclusters in children.items():
        representatives = {min(child): child for child in subclusters}
        size = min(3, len(representatives))
        restrictions = {}
        for subset in combinations(sorted(representatives), size):
            subset = frozenset(subset)
            if size == 2:
                source = next(graph for triple, graph in trinets.items() if subset <= triple)
                graph = project(source, subset)
                partition = (graph, chains(blocks(graph)))
            else:
                partition = (trinets[subset], observations[subset])
            restrictions[subset] = local_shape(
                partition, {label: representatives[label] for label in subset}, suffix_lengths
            )
        local[cluster] = (representatives, restrictions)
    return clusters, unary, local
