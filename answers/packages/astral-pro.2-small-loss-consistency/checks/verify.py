#!/usr/bin/env python3
"""Enumerate edge rootings and check their costs and tags independently."""

from functools import cache
from itertools import combinations


def join(left, right):
    return tuple(sorted((left, right), key=repr))


@cache
def all_trees(size, species):
    if size == 1:
        return {next(iter(species))} if len(species) == 1 else set()

    child_species = [(species, species)]
    for count in range(1, len(species)):
        for subset in combinations(sorted(species), count):
            left = frozenset(subset)
            child_species.append((left, species - left))

    return {
        join(left, right)
        for left_size in range(1, size)
        for left_species, right_species in child_species
        for left in all_trees(left_size, left_species)
        for right in all_trees(size - left_size, right_species)
    }


def unroot(tree):
    neighbors = []
    labels = {}

    def add(node):
        vertex = len(neighbors)
        neighbors.append([])
        if isinstance(node, str):
            labels[vertex] = node
        else:
            for child in node:
                child_vertex = add(child)
                neighbors[vertex].append(child_vertex)
                neighbors[child_vertex].append(vertex)
        return vertex

    add(tree)
    left, right = neighbors[0]
    neighbors[left].remove(0)
    neighbors[right].remove(0)
    neighbors[left].append(right)
    neighbors[right].append(left)
    return neighbors, labels, (left, right)


def root_results(neighbors, labels, edge):
    tags = {}
    parents = {}

    def contribution(left, right):
        if not left & right:
            return 0
        return 1 + int(not left <= right) + int(not right <= left)

    def traverse(vertex, parent):
        parents[vertex] = parent
        if vertex in labels:
            return frozenset((labels[vertex],)), 0
        left, right = [other for other in neighbors[vertex] if other != parent]
        left_species, left_cost = traverse(left, vertex)
        right_species, right_cost = traverse(right, vertex)
        local_cost = contribution(left_species, right_species)
        tags[vertex] = local_cost > 0
        return left_species | right_species, left_cost + right_cost + local_cost

    left, right = edge
    left_species, left_cost = traverse(left, right)
    right_species, right_cost = traverse(right, left)
    parents[left] = parents[right] = 0
    root_cost = contribution(left_species, right_species)
    return left_cost + right_cost + root_cost, tags, parents, root_cost > 0


def triple_lca_tags(result, leaves):
    _, tags, parents, root_tag = result
    ancestors = {}
    for leaf in leaves:
        chain = [leaf]
        while chain[-1] != 0:
            chain.append(parents[chain[-1]])
        ancestors[leaf] = tuple(chain)

    triple_tags = []
    for a, b, c in combinations(leaves, 3):
        lca = next(u for u in ancestors[a] if u in ancestors[b] and u in ancestors[c])
        triple_tags.append(root_tag if lca == 0 else tags[lca])
    return triple_tags


def main():
    tree_count = rooting_count = ties = triple_checks = 0
    for species_count in range(1, 5):
        species = frozenset("ABCD"[:species_count])
        for size in range(max(2, species_count), 10):
            for tree in all_trees(size, species):
                tree_count += 1
                graph, labels, true_edge = unroot(tree)
                true_result = root_results(graph, labels, true_edge)
                true_cost, true_tags, _, _ = true_result
                true_triples = triple_lca_tags(true_result, labels)
                for vertex, adjacent in enumerate(graph):
                    if vertex == 0:
                        continue
                    for other in adjacent:
                        if other <= vertex:
                            continue
                        rooting_count += 1
                        result = root_results(graph, labels, (vertex, other))
                        cost, tags, _, _ = result
                        assert cost >= true_cost, (tree, true_edge, vertex, other)
                        if cost == true_cost:
                            assert tags == true_tags, (tree, vertex, other)
                            if {vertex, other} != set(true_edge):
                                ties += 1
                                assert triple_lca_tags(result, labels) == true_triples
                                triple_checks += len(true_triples)
    print(f"{tree_count} trees, {rooting_count} rootings, {ties} alternative minima")
    print(f"{triple_checks} triple-LCA tags checked across distinct minimizing roots")

    # True history on (D,(C,(A,B))) after reciprocal losses below a duplication.
    discordant = ("D", (("A", "C"), "B"))
    graph, labels, original_root = unroot(discordant)
    cost, tags, _, _ = root_results(graph, labels, original_root)
    assert cost == 0 and not any(tags.values())
    assert {frozenset(labels[v] for v in graph[u] if v in labels)
            for u in tags} == {frozenset("AC"), frozenset("BD")}
    print("verified the discordant single-copy family and its inferred speciation tags")

    # A stem duplication creates a quartet whose two anchors are speciation
    # nodes but whose triple LCAs all occur at the duplication.
    pure_copy = (("A", "B"), ("C", "D"))
    graph, labels, original_root = unroot((pure_copy, pure_copy))
    leaves_by_species = {species: [leaf for leaf in labels if labels[leaf] == species]
                         for species in "ABCD"}
    leaves = [leaves_by_species["A"][0], leaves_by_species["B"][1],
              leaves_by_species["C"][0], leaves_by_species["D"][1]]
    result = root_results(graph, labels, original_root)
    _, tags, _, root_tag = result
    assert root_tag and all(not tags[u] for u in original_root)
    assert triple_lca_tags(result, leaves) == [True] * 4
    print("verified the triple-LCA rule excludes a discordant anchored quartet")



if __name__ == "__main__":
    main()
