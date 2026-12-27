"""Compare labelled binary mixed networks by their bridge trees and compressed blobs."""

from argparse import ArgumentParser
from collections import defaultdict
from itertools import permutations
import json
from pathlib import Path
import sys


class Network:
    def __init__(self, data):
        self.labels = {vertex: taxon for taxon, vertex in data["leaves"].items()}
        if not self.labels or len(self.labels) != len(data["leaves"]):
            raise ValueError("Distinct vertices must carry the nonempty set of leaf labels")
        self.edges = tuple(map(tuple, data["edges"]))
        self.incident = defaultdict(list)
        for number, (a, b, directed) in enumerate(self.edges):
            self.incident[a].append((number, b, 1 if directed else 0))
            self.incident[b].append((number, a, -1 if directed else 0))
        for leaf in self.labels:
            self.incident[leaf]
        if len(self.incident) > 1:
            if any(len(links) != (1 if v in self.labels else 3) for v, links in self.incident.items()):
                raise ValueError("The graph must be binary with exactly the specified leaves")


def bridge_ids(network):
    entered, low, bridges = {}, {}, set()
    for root in network.incident:
        if root in entered:
            continue
        entered[root] = low[root] = len(entered)
        stack = [(root, None, None, iter(network.incident[root]))]
        while stack:
            here, parent, parent_edge, iterator = stack[-1]
            step = next(iterator, None)
            if step is None:
                stack.pop()
                if parent is not None:
                    low[parent] = min(low[parent], low[here])
                    if low[here] > entered[parent]:
                        bridges.add(parent_edge)
                continue
            edge, other, _ = step
            if edge == parent_edge:
                continue
            if other in entered:
                low[here] = min(low[here], entered[other])
            else:
                entered[other] = low[other] = len(entered)
                stack.append((other, here, edge, iter(network.incident[other])))
    return bridges


def decompose(network):
    remaining = set(network.incident)
    bridges = bridge_ids(network)
    partition, interior = {}, []
    while remaining:
        head = remaining.pop()
        group = {head: []}
        pending = [head]
        while pending:
            here = pending.pop()
            partition[here] = len(interior)
            for step in network.incident[here]:
                edge, other, _ = step
                if edge in bridges:
                    continue
                group[here].append(step)
                if other in remaining:
                    remaining.remove(other)
                    pending.append(other)
                    group[other] = []
        interior.append(group)

    adjacent = [[] for _ in interior]
    for edge in bridges:
        a, b, directed = network.edges[edge]
        if directed:
            raise ValueError("Reticulation arcs cannot be bridges")
        av, bv = partition[a], partition[b]
        adjacent[av].append((bv, a))
        adjacent[bv].append((av, b))

    marked = {partition[v]: label for v, label in network.labels.items()}
    unlabelled_leaves = [i for i, links in enumerate(adjacent) if len(links) == 1 and i not in marked]
    if len(unlabelled_leaves) > 1:
        raise ValueError("A singly rooted network has at most one unlabelled leaf blob")
    names = {v: (1, label) for v, label in marked.items()}
    if unlabelled_leaves:
        names[unlabelled_leaves[0]] = (0, "")
    root = partition[min(network.labels, key=network.labels.__getitem__)]
    parents = {root: None}
    subtree_order = [root]
    for here in subtree_order:
        for outside, _ in adjacent[here]:
            if outside != parents[here]:
                parents[outside] = here
                subtree_order.append(outside)
    if len(subtree_order) != len(interior):
        raise ValueError("The input must be connected")
    children = {u: [] for u in subtree_order}
    for u in subtree_order[1:]:
        children[parents[u]].append(u)
    minima = {}
    for here in reversed(subtree_order):
        ranked = [minima[x] for x in children[here]]
        if here in names:
            ranked.append(names[here])
        minima[here] = min(ranked)
        children[here].sort(key=minima.__getitem__)

    canonical_order = [root]
    for here in canonical_order:
        canonical_order.extend(children[here])
    ids = {part: index for index, part in enumerate(canonical_order)}
    tree = tuple((names.get(here), tuple(ids[child] for child in children[here]))
                 for here in canonical_order)
    ordered_blobs = [(interior[i], {port: ids[outside] for outside, port in adjacent[i]})
                     for i in canonical_order]
    return tree, ordered_blobs


def cycle_records(graph, ports, anchor):
    records = []
    for start_edge in graph[anchor]:
        vertex, step = anchor, start_edge
        word, vertices = [], []
        while True:
            edge, following, sign = step
            word.append((ports[vertex], sign))
            vertices.append(vertex)
            if following == anchor:
                break
            vertex = following
            (step,) = (entry for entry in graph[vertex] if entry[0] != edge)
        records.append((tuple(word), tuple(vertices)))
    return records


def cycle_count(left, left_ports, right, right_ports):
    marker = min(left_ports.values())
    a = next(v for v in left_ports if left_ports[v] == marker)
    b = next(v for v in right_ports if right_ports[v] == marker)
    expected, _ = cycle_records(left, left_ports, a)[0]
    return len({vertices for word, vertices in cycle_records(right, right_ports, b) if word == expected})


def compressed_core(graph, ports, word_ids):
    core = {v: defaultdict(list) for v, neighbors in graph.items() if len(neighbors) == 3}
    visited = set()

    def intern(word):
        return word_ids.setdefault(word, len(word_ids))

    for start in core:
        for edge, other, sign in graph[start]:
            if edge in visited:
                continue
            visited.add(edge)
            word = [sign]
            while other not in core:
                word.append(ports[other])
                (step,) = (e for e in graph[other] if e[0] != edge)
                edge, other, sign = step
                visited.add(edge)
                word.append(sign)
            reversed_word = tuple(-v if i % 2 == 0 else v
                                  for i, v in enumerate(reversed(word)))
            forward = tuple(word)
            if start == other:
                core[start][other].append(intern(min(forward, reversed_word)))
            else:
                core[start][other].append(intern(forward))
                core[other][start].append(intern(reversed_word))
    return {v: {w: tuple(sorted(values)) for w, values in row.items()}
            for v, row in core.items()}


def core_count(left, right):
    if len(left) != len(right):
        return 0

    def vertex_key(graph, v):
        return graph[v].get(v, ()), sorted(color for w, color in graph[v].items() if w != v)

    left_keys = {v: vertex_key(left, v) for v in left}
    right_keys = {v: vertex_key(right, v) for v in right}
    first = next(iter(left))
    choices = [({first: v}, [first]) for v in right
               if left_keys[first] == right_keys[v]]
    count = 0
    while choices:
        alignment, bag = choices.pop()
        if not bag:
            count += 1
            continue
        here, *todo = bag
        target = alignment[here]
        if any(left[here].get(u, ()) != right[target].get(v, ()) for u, v in alignment.items()):
            continue
        already = set(alignment.values())
        unknown = [u for u in left[here] if u not in alignment]
        possible = [v for v in right[target] if v not in already]
        if len(unknown) != len(possible):
            continue
        for ordering in permutations(possible):
            added = dict(zip(unknown, ordering, strict=True))
            if all(left_keys[u] == right_keys[v] for u, v in added.items()):
                choices.append((alignment | added, [*todo, *unknown]))
    return count


def count_isomorphisms(first, second):
    left_tree, left_blobs = decompose(first)
    right_tree, right_blobs = decompose(second)
    if left_tree != right_tree:
        return []
    factors = []
    for (left, left_ports), (right, right_ports) in zip(left_blobs, right_blobs, strict=True):
        if len(left) != len(right):
            return []
        if all(not links for links in left.values()):
            if any(right.values()):
                return []
            continue
        if all(len(links) == 2 for links in left.values()):
            factor = (cycle_count(left, left_ports, right, right_ports)
                      if all(len(links) == 2 for links in right.values()) else 0)
        else:
            words = {}
            factor = core_count(compressed_core(left, left_ports, words),
                                compressed_core(right, right_ports, words))
        if not factor:
            return []
        factors.append(factor)
    return factors or [1]


def exact_product(factors):
    if not factors:
        return 0
    current = factors
    while len(current) > 1:
        paired = [a * b for a, b in zip(current[::2], current[1::2])]
        if len(current) % 2:
            paired.append(current[-1])
        current = paired
    return current[0]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("left", type=Path)
    parser.add_argument("right", nargs="?", type=Path)
    args = parser.parse_args()
    left = Network(json.loads(args.left.read_text()))
    right = Network(json.loads(args.right.read_text())) if args.right else left
    factors = count_isomorphisms(left, right)
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    print(json.dumps({"isomorphic": bool(factors), "count": str(exact_product(factors)),
                      "nontrivial_blob_factors": [value for value in factors if value > 1]}, indent=2))


if __name__ == "__main__":
    main()
