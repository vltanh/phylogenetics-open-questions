#!/usr/bin/env python3
"""Exhaustive small-graph checks via literal marked binary trees.

Every edge of every rooted binary tree on at most five labelled leaves is
independently marked 0/1. An arc is computed by walking from the actual LCA
to its target leaf. No last-mark/rank characterization is used here.
"""

from functools import lru_cache
from itertools import combinations


@lru_cache(None)
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    result = []
    for size in range(len(labels)-1):
        for chosen in combinations(labels[1:], size):
            left = (labels[0],) + chosen
            right = tuple(v for v in labels[1:] if v not in chosen)
            result.extend((a,b) for a in trees(left) for b in trees(right))
    return tuple(result)


def pair_order(n):
    return tuple((u,v) for u in range(n) for v in range(n) if u != v)


def graph_mask(n, edges):
    return sum(1 << i for i,pair in enumerate(pair_order(n)) if pair in edges)


def graph_edges(n, mask):
    return {pair for i,pair in enumerate(pair_order(n)) if mask >> i & 1}


def tree_graphs(n):
    graphs = set()
    marked_trees = 0
    for tree in trees(tuple(range(n))):
        paths, edge_index = {}, {}

        def visit(node, address=()):
            if address:
                edge_index[address] = len(edge_index)
            if isinstance(node, int):
                paths[node] = address
            else:
                visit(node[0], address+(0,))
                visit(node[1], address+(1,))

        visit(tree)
        arc_masks = []
        for u,v in pair_order(n):
            first, second = paths[u], paths[v]
            lca = 0
            while lca < min(len(first),len(second)) and first[lca] == second[lca]:
                lca += 1
            arc_masks.append(sum(1 << edge_index[second[:depth]]
                                 for depth in range(lca+1,len(second)+1)))
        for marking in range(1 << len(edge_index)):
            graphs.add(sum(1 << i for i, path in enumerate(arc_masks) if marking & path))
            marked_trees += 1
    return graphs, marked_trees


def topological_order(vertices, edges):
    remaining = set(vertices)
    result = []
    while remaining:
        source = next((v for v in sorted(remaining)
                       if all((u,v) not in edges for u in remaining)), None)
        if source is None:
            return None
        remaining.remove(source)
        result.append(source)
    return result


def largest_transitive(n, edges):
    best = []
    for mask in range(1 << n):
        subset = [v for v in range(n) if mask >> v & 1]
        order = topological_order(subset, edges)
        if order is not None and len(order) > len(best):
            best = order
    return best


def tournaments(n):
    pairs = tuple(combinations(range(n), 2))
    for choices in range(1 << len(pairs)):
        yield {pair if choices >> i & 1 else pair[::-1] for i,pair in enumerate(pairs)}


def amplify(n, edges, anchors):
    return (set(edges)
            | {(u,v) for u in range(n) for v in range(n,n+anchors)}
            | {(u,v) for u,v in combinations(range(n,n+anchors),2)})


def completion_from_order(n, order, anchors):
    chain = order + list(range(n,n+anchors))
    forbidden = {(chain[j],chain[i]) for i in range(len(chain)) for j in range(i+1,len(chain))}
    return set(pair_order(n+anchors)) - forbidden


def main():
    marked_total = distinct_total = anchor_checks = reduction_checks = 0
    graph_sets = {}
    for size in range(1,6):
        graphs, marked = tree_graphs(size)
        graph_sets[size] = graphs
        marked_total += marked
        distinct_total += len(graphs)
        for mask in graphs:
            edges = graph_edges(size, mask)
            if not all((u,v) in edges or (v,u) in edges for u,v in combinations(range(size),2)):
                continue
            for anchor in range(size):
                missing = [v for v in range(size) if v != anchor and (anchor,v) not in edges]
                assert topological_order(missing, edges) is not None, (size,edges,anchor)
                anchor_checks += 1
    for n in range(1,5):
        for source in tournaments(n):
            order = largest_transitive(n, source)
            deficit = n-len(order)
            for anchors in range(1,6-n):
                size = n+anchors
                target = amplify(n, source, anchors)
                target_mask = graph_mask(size,target)
                candidate = completion_from_order(n,order,anchors)
                assert target <= candidate
                assert graph_mask(size,candidate) in graph_sets[size]
                candidate_cost = len(candidate-target)
                optimum = min((mask ^ target_mask).bit_count()
                              for mask in graph_sets[size] if mask & target_mask == target_mask)
                assert anchors*deficit <= optimum <= candidate_cost <= anchors*deficit+n*n
                # Every completion yields a feedback set from its best anchor.
                for mask in graph_sets[size]:
                    if mask & target_mask != target_mask:
                        continue
                    edges = graph_edges(size,mask)
                    recovered = min(sum((anchor,v) in edges for v in range(n))
                                    for anchor in range(n,size))
                    cost = (mask ^ target_mask).bit_count()
                    assert deficit <= recovered and anchors*recovered <= cost
                reduction_checks += 1
    print(f"PASS: {marked_total} literal marked trees; {distinct_total} distinct Fitch graphs "
          f"across sizes1..5; {anchor_checks} anchor-chain checks; {reduction_checks} "
          "amplified tournament instances, including all eligible completions.")


if __name__ == '__main__':
    main()
