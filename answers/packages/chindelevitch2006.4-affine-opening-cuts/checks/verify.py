#!/usr/bin/env python3
"""Independent enumeration of weak reconstructions and opening factors."""
from itertools import combinations, product
from random import Random

from solver import (ANCHOR, DELETE, INSERT, Edge, InfeasibleAssignment, Network,
                    UnsupportedOpening, add_opening, affine_cost, forced_root_optimum,
                    graph, solve_cut, weighted_vertex_cover)


def explicit_cost(edges, rows):
    total = 0
    for e in edges:
        pairs = list(zip(rows[e.parent], rows[e.child]))
        separators = [-1] + [i for i, p in enumerate(pairs) if p == ANCHOR] + [len(pairs)]
        for a, b in zip(separators, separators[1:]):
            m = pairs[a+1:b].count(INSERT)
            n = pairs[a+1:b].count(DELETE)
            total += m*e.insertion_length + (e.insertion_open if m else 0)
            total += n*e.deletion_length + (e.deletion_open if n else 0)
    return total


def path(adj, start, end):
    before = {start: None}
    todo = [start]
    for u in todo:
        if u == end:
            break
        for v in adj[u]:
            if v not in before:
                before[v] = u
                todo.append(v)
    result = []
    while end is not None:
        result.append(end)
        end = before[end]
    return result


def weak_optimum(edges, leaves):
    adjacent = graph(edges)
    columns = []
    for c in range(len(next(iter(leaves.values())))):
        fixed = {v: row[c] for v, row in leaves.items()}
        for u, v in combinations([i for i, b in fixed.items() if b], 2):
            fixed.update(dict.fromkeys(path(adjacent, u, v), 1))
        columns.append(list(product(*( (fixed[v],) if v in fixed else (0, 1)
                                       for v in range(len(adjacent)) ))))
    return min(explicit_cost(edges, tuple(zip(*sequence))) for sequence in product(*columns))


def check_openings():
    masks = [{(0,0)}, {INSERT}, {DELETE}, {ANCHOR}, {(0,0), INSERT},
             {(0,0), DELETE}, {INSERT, ANCHOR}, {DELETE, ANCHOR},
             {(0,0), DELETE, ANCHOR}, {(0,0), INSERT, ANCHOR}]
    accepted = rejected = labels = 0
    for choices in product(masks, repeat=3):
        for direction in [INSERT, DELETE]:
            probe = Network(6)
            block = [((2+2*c, 3+2*c), options) for c, options in enumerate(choices)]
            try:
                add_opening(probe, block, direction, 3)
            except UnsupportedOpening:
                rejected += 1
                continue
            accepted += 1
            for selected in product(*choices):
                network = Network(6)
                add_opening(network, block, direction, 3)
                for c, (x, y) in enumerate(selected):
                    network.force(2+2*c, x)
                    network.force(3+2*c, y)
                value, _ = network.solve()
                expected = explicit_cost([Edge(0, 1, 0, 3 if direction == INSERT else 0,
                                               0, 3 if direction == DELETE else 0)],
                                         tuple(zip(*selected)))
                assert value == expected
                labels += 1
    assert accepted and rejected
    return accepted, rejected, labels


def check_trees():
    rng = Random(17)
    topo = [(0,1), (0,2), (1,3), (1,4), (2,5), (2,6)]
    regular = unsupported = rooted = guessed = 0
    for i in range(144):
        width = rng.randrange(1, 4)
        leaves = {v: tuple(rng.randrange(2) for _ in range(width)) for v in range(3,7)}
        if i % 3 == 0:
            # These leaves force vertex 0 on every nonempty column.
            leaves[3] = leaves[5] = (1,)*width
        elif i % 3 == 1:
            # This common hull is rooted most economically at vertex 1.
            leaves[3] = leaves[4] = (1,)*width
        edges = [Edge(a, b, rng.randrange(4), rng.randrange(4), rng.randrange(4), rng.randrange(4))
                 for a, b in topo]
        expected = weak_optimum(edges, leaves)
        try:
            cost, rows, _ = solve_cut(edges, leaves)
            assert cost == explicit_cost(edges, rows) == affine_cost(edges, rows) == expected
            regular += 1
        except UnsupportedOpening:
            unsupported += 1
        if i % 3 < 2:
            result, _, bits = forced_root_optimum(edges, leaves, i % 3)
            cost, rows, _ = result
            assert cost == explicit_cost(edges, rows) == expected
            guessed += bits > 0
            rooted += 1
    assert guessed > 0
    return regular, unsupported, rooted, guessed


def check_cover():
    rng = Random(35)
    for _ in range(180):
        n = rng.randrange(2, 10)
        links = [(rng.randrange(i), i) for i in range(1, n) if rng.randrange(3)]
        adjacent = [[] for _ in range(n)]
        for u, v in links:
            adjacent[u].append(v)
            adjacent[v].append(u)
        weights = [rng.randrange(10) for _ in adjacent]
        chosen = weighted_vertex_cover(adjacent, weights)
        assert all(u in chosen or v in chosen for u, v in links)
        options = [sum(weights[i] for i, b in enumerate(bits) if b)
                   for bits in product((0, 1), repeat=n)
                   if all(bits[u] or bits[v] for u, v in links)]
        assert sum(weights[v] for v in chosen) == min(options)


def check_both_directions():
    # Root with left cherry A,B and right subtree C,(D,E); E is always absent.
    topo = [(0,1), (0,2), (1,3), (1,4), (2,5), (2,6), (6,7), (6,8)]
    edges = [Edge(u, v, 0, int(v in [3,4,5,7]), 10 if v == 8 else 0, int(v == 8))
             for u, v in topo]
    leaves = {3:(1,0,0), 4:(1,0,0), 5:(0,1,0), 7:(0,1,1), 8:(0,0,0)}
    value, rows, terms = solve_cut(edges, leaves)
    assert value == weak_optimum(edges, leaves) == 12
    assert rows[6][1] == 1 and rows[6][2] == 0
    assert terms["constant"] and terms["runs"]


def check_submodular_obstruction():
    edge = Edge(0, 1, 0, 0, 0, 1)
    a, b = ((0, 1), (0, 1)), ((1, 1), (0, 0))
    union = tuple(tuple(max(x, y) for x, y in zip(r, s)) for r, s in zip(a, b))
    intersection = tuple(tuple(min(x, y) for x, y in zip(r, s)) for r, s in zip(a, b))
    assert [explicit_cost([edge], rows) for rows in [a, b, union, intersection]] == [0, 1, 1, 1]


def check_large_component():
    next_id = 5
    links = [(0,1), (0,2), (2,3), (2,4)]
    optional_leaves = []
    def attach(u, depth):
        nonlocal next_id
        if not depth:
            optional_leaves.append(u)
            return
        left, right = next_id, next_id+1
        next_id += 2
        links.extend([(u,left), (u,right)])
        attach(left, depth-1)
        attach(right, depth-1)

    attach(4, 4)
    width = 20
    marked = optional_leaves[0]
    leaves = {1:(1,)*width, 3:(1,)*width} | {
        v: tuple(c % 2 if v == marked else 0 for c in range(width))
        for v in optional_leaves}
    edges = [Edge(u, v, 1, 0, 2, int(v in optional_leaves and v != marked)) for u, v in links]
    value, rows, encodings = solve_cut(edges, leaves)
    assert value == affine_cost(edges, rows) == explicit_cost(edges, rows)
    assert encodings["or"] == 14 and encodings["constant"] == 1
    print("One cut solved the full binary fixture with 14 live flags in one dependency component.")


def main():
    print("Opening factors accepted, declined, and checked labelings:", check_openings())
    print("Direct-cut accepted/declined, forced-root comparisons, and cases requiring guesses:", check_trees())
    check_cover()
    check_both_directions()
    check_submodular_obstruction()
    check_large_component()
    print("180 weighted covers, the genuine insertion/deletion example, and the obstruction passed.")

if __name__ == "__main__":
    main()
