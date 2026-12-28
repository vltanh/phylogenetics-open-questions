#!/usr/bin/env python3
"""Independent literal-cactus restriction checks for dense qnet recognition."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product, permutations
import json
import random
from recognize import DecoratedTree, Reject, cycle, split, recognize


def parts(xs):
    if not xs:
        yield ()
        return
    a, *tail = xs
    for p in parts(tail):
        yield (frozenset([a]),) + p
        for i in range(len(p)):
            yield p[:i] + (p[i] | {a},) + p[i + 1:]


@lru_cache(None)
def hierarchies(xs):
    if len(xs) == 1:
        return (frozenset([frozenset(xs)]),)
    result = []
    for partition in parts(list(xs)):
        if len(partition) < 2:
            continue
        for chosen in product(*(hierarchies(tuple(sorted(c))) for c in partition)):
            result.append(frozenset([frozenset(xs)]).union(*chosen))
    return tuple(result)


def decorations(tree):
    vertices = [v for v in tree.nodes if len(tree.adj[v]) > 1]
    options = []
    for v in vertices:
        neighbors = sorted(tree.adj[v])
        if len(neighbors) == 3:
            options.append([None, neighbors])
        else:
            options.append([[neighbors[0]] + list(p) for p in permutations(neighbors[1:])
                            if p[0] < p[-1]])
    for chosen in product(*options):
        tree.orders = {}
        for v, order in zip(vertices, chosen):
            tree.cyclic[v] = order is not None
            if order is not None:
                tree.orders[v] = order
        tree.positions = {v: {u: i for i, u in enumerate(order)} for v, order in tree.orders.items()}
        yield tree


def graph_restriction(labels, edges, leaves):
    """Source definition, independently: union all paths, suppress 2-vertices.

    This intentionally does not use blob trees, medians, or the production codec.
    """
    graph = defaultdict(set)
    for a, b in edges:
        graph[a].add(b)
        graph[b].add(a)
    keep_edges = set()
    for x, y in combinations(leaves, 2):
        start, end = labels[x], labels[y]
        stack = [(start, (start,))]
        while stack:
            u, path = stack.pop()
            if u == end:
                keep_edges.update(tuple(sorted((a, b))) for a, b in zip(path, path[1:]))
            else:
                for v in graph[u] - set(path):
                    stack.append((v, path + (v,)))
    h = defaultdict(set)
    for a, b in keep_edges:
        h[a].add(b)
        h[b].add(a)
    terminal = {labels[x] for x in leaves}
    while True:
        removable = [v for v in h if v not in terminal and len(h[v]) == 2]
        if not removable:
            break
        v = removable[0]
        a, b = h.pop(v)
        h[a].remove(v)
        h[b].remove(v)
        h[a].add(b)
        h[b].add(a)
    assert all(len(h[v]) in (1, 3) for v in h), h
    for a in h:
        for b in h[a]:
            visited = {a}
            queue = [a]
            for u in queue:
                for v in h[u]:
                    if {u, v} == {a, b}:
                        continue
                    if v not in visited:
                        visited.add(v)
                        queue.append(v)
            if b in visited:
                continue
            left = [x for x in leaves if labels[x] in visited]
            if len(left) != 2:
                continue
            right = [x for x in leaves if x not in left]
            remainder = set(h) - visited
            rank_left = sum(len(h[u] & visited) for u in visited) // 2 - len(visited) + 1
            rank_right = sum(len(h[u] & remainder) for u in remainder) // 2 - len(remainder) + 1
            return split(*left, *right, rank_left > 0, rank_right > 0)
    internal = set(h) - terminal
    start = min(internal)
    order_nodes, previous, current = [start], None, start
    while len(order_nodes) < len(internal):
        nxt = next(v for v in sorted(h[current] & internal) if v != previous and v not in order_nodes)
        order_nodes.append(nxt)
        previous, current = current, nxt
    inv = {next(iter(h[labels[x]])): x for x in leaves}
    return cycle([inv[v] for v in order_nodes])


def all_qnets(leaves):
    a, b, c, d = leaves
    result = []
    for x, y, z, w in ((a, b, c, d), (a, c, b, d), (a, d, b, c)):
        for left, right in product((False, True), repeat=2):
            result.append(split(x, y, z, w, left, right))
    result += list({cycle(p) for p in permutations(leaves)})
    assert len(set(result)) == 15
    return sorted(result)


def run(exhaustive_tables=False):
    counts = {"literal_networks": 0, "literal_quartets": 0,
              "mutated_tables": 0, "all_five_taxon_tables": 0}
    profile_sets = {}
    for n in (4, 5, 6):
        taxa = tuple(range(n))
        foursets = list(combinations(taxa, 4))
        profiles = set()
        for hierarchy in hierarchies(taxa[1:]):
            for tree in decorations(DecoratedTree(taxa, hierarchy)):
                labels, edges = tree.expand()
                graph_table = {s: graph_restriction(labels, edges, s) for s in foursets}
                assert all(tree.qnet(s) == q for s, q in graph_table.items())
                result = recognize(taxa, graph_table)
                assert all(result.qnet(s) == q for s, q in graph_table.items())
                profiles.add(tuple(graph_table[s] for s in foursets))
                counts["literal_networks"] += 1
                counts["literal_quartets"] += len(foursets)
        profile_sets[n] = profiles
        assert len(profiles) == sum(1 for h in hierarchies(taxa[1:])
                                    for _ in decorations(DecoratedTree(taxa, h)))
        # Mutations may be compatible. Compare with the complete graph census.
        rng = random.Random(410 + n)
        originals = sorted(profiles)
        for _ in range(min(3000, 10 * len(originals))):
            entries = list(rng.choice(originals))
            i = rng.randrange(len(foursets))
            entries[i] = rng.choice(all_qnets(foursets[i]))
            table = dict(zip(foursets, entries))
            try:
                recognize(taxa, table)
                accepted = True
            except Reject:
                accepted = False
            assert accepted == (tuple(entries) in profiles), (n, entries)
            counts["mutated_tables"] += 1
    if exhaustive_tables:
        taxa = tuple(range(5))
        supports = list(combinations(taxa, 4))
        for entries in product(*(all_qnets(s) for s in supports)):
            try:
                recognize(taxa, dict(zip(supports, entries)))
                accepted = True
            except Reject:
                accepted = False
            assert accepted == (entries in profile_sets[5])
            counts["all_five_taxon_tables"] += 1
    print(json.dumps({"passed": counts, "distinct_profiles":
                      {str(n): len(s) for n, s in profile_sets.items()}}, indent=2))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--all-five-taxon-tables", action="store_true")
    run(parser.parse_args().all_five_taxon_tables)
