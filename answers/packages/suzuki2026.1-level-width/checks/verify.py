#!/usr/bin/env python3
"""Independent finite checks of witness profiles and protected binary ladders."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from forced_ladder import construct
from level_profiles import support_profiles, upward_rounding


def adjacency(vertices, edges):
    neighbors = {v: set() for v in vertices}
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    return neighbors


def reach(neighbors, start, deleted=None):
    seen = {start}
    work = [start]
    while work:
        v = work.pop()
        for z in neighbors[v]:
            if z != deleted and z not in seen:
                seen.add(z)
                work.append(z)
    return seen


def blocks(vertices, edges):
    neighbors = adjacency(vertices, edges)
    indices, low, stack, result = {}, {}, [], []

    def dfs(node, parent):
        indices[node] = len(indices)
        low[node] = indices[node]
        for child in neighbors[node]:
            if child == parent:
                continue
            if child not in indices:
                edge = (node, child)
                stack.append(edge)
                dfs(child, node)
                low[node] = min(low[node], low[child])
                if low[child] >= indices[node]:
                    block = set()
                    while True:
                        pair = stack.pop()
                        block.update(pair)
                        if pair == edge:
                            break
                    result.append(block)
            elif indices[child] < indices[node]:
                stack.append((node, child))
                low[node] = min(low[node], indices[child])

    for v in vertices:
        if v not in indices:
            dfs(v, None)
            if not neighbors[v]:
                result.append({v})
    return result


def level(vertices, edges):
    retics = {v for v, count in Counter(v for _, v in edges).items() if count == 2}
    return max((len(retics & b) for b in blocks(vertices, edges)), default=0)


def check_networks():
    checks = 0
    rng = random.Random(2197)
    for size in range(3, 21):
        arcs, order, bags, links, support, choices = construct(size)
        positions = {v: i for i, v in enumerate(order)}
        assert set(positions) == {v for e in arcs for v in e}
        assert len(order) == len(positions)
        assert all(positions[a] < positions[b] for a, b in arcs)
        for i in range(len(order) + 1):
            assert sum(positions[a] < i <= positions[b] for a, b in arcs) <= 5
        bag_tree = adjacency(range(len(bags)), links)
        assert len(links) == len(bags)-1 and len(reach(bag_tree, 0)) == len(bags)
        assert all(len(b) <= 3 for b in bags)
        assert all(any({u, v} <= bag for bag in bags) for u, v in arcs)
        for v in order:
            contains = {i for i, bag in enumerate(bags) if v in bag}
            subtree = {i: bag_tree[i] & contains for i in contains}
            assert reach(subtree, next(iter(contains))) == contains
        indeg = Counter(v for _, v in arcs)
        outdeg = Counter(v for v, _ in arcs)
        for v in order:
            pair = indeg[v], outdeg[v]
            assert pair == (0, 2) if v == "a0" else pair in ((1, 0), (1, 2), (2, 1))
        assert level(order, support) == size - 1
        base = arcs - {e for pair in choices for e in pair}
        if size in (3, 4):
            options = product(range(3), repeat=len(choices))
        else:
            options = (tuple(rng.randrange(3) for _ in choices) for _ in range(10))
        smallest = len(order)
        for option in options:
            selected = set(base)
            for setting, pair in zip(option, choices):
                selected.update(pair if setting == 2 else [pair[setting]])
            cin = Counter(v for _, v in selected)
            cout = Counter(v for v, _ in selected)
            assert all(cin[v] >= 1 for v in order if v != "a0")
            assert all(cout[v] >= 1 for v in order if outdeg[v])
            value = level(order, selected)
            smallest = min(smallest, value)
            assert value >= size - 1
            checks += 1
        if size in (3, 4):
            assert smallest == size - 1

    # An almost-binary articulation reticulation belongs to both nontrivial blocks.
    arcs = {("s", "a"), ("s", "b"), ("a", "v"), ("b", "v"), ("v", "c"),
            ("v", "d"), ("c", "z"), ("d", "z"), ("z", "leaf")}
    vertices = {a for edge in arcs for a in edge}
    graph = adjacency(vertices, arcs)
    decomposition = blocks(vertices, arcs)
    assert level(vertices, arcs) == 2
    for u in vertices:
        for v in vertices - {u}:
            logical = all(v in reach(graph, u, x) for x in vertices - {u, v})
            assert logical == any({u, v} <= component for component in decomposition)
    return checks


def brute_profiles(terms, parent, states):
    """List state-weight possibilities for every support labeling."""
    output = set()
    for choice in product(range(2), repeat=len(terms)):
        possible = [[] for _ in range(len(terms))]
        for i, which in enumerate(choice):
            possible[i] = [(state, count) for (), state, count in terms[i][which]]
        counts = [[] for _ in range(states)]
        for combination in product(*possible):
            targets = tuple(state for state, _ in combination)
            total = sum(count for _, count in combination)
            for children, state, added in parent:
                if children == targets:
                    counts[state].append(total + added)
        output.add(tuple(max(values, default=None) for values in counts))
    return output


def check_profiles():
    rng = random.Random(782)
    checks = 0
    states = 4
    choose = 2
    for _ in range(100):
        terms = []
        for _ in range(3):
            terms.append({bit: [((), state, rng.randrange(2))
                                 for state in range(states) if rng.randrange(3)]
                          for bit in range(choose)})
        parent = [(child_states, rng.randrange(states), rng.randrange(2))
                  for child_states in product(range(states), repeat=3) if rng.randrange(4)]
        truth = brute_profiles(terms, parent, states)

        def evaluate(compress):
            tables = [support_profiles([], term, states, compress) for term in terms]
            return support_profiles(tables, {0: parent}, states, compress)

        assert set(evaluate(lambda value: value)) == truth
        for cap in (0, 1, 2, 3):
            project = lambda value: min(cap + 1, value)
            assert set(evaluate(project)) == {
                tuple(None if v is None else project(v) for v in row) for row in truth
            }

        def objective(row):
            return max((v for v in row if v is not None), default=None)

        best = min(v for row in truth if (v := objective(row)) is not None)
        for epsilon in (F(1, 7), F(1, 2), F(1)):
            compress = upward_rounding(4, 2, epsilon)
            upper = min(v for row in evaluate(compress) if (v := objective(row)) is not None)
            assert best <= upper <= (1+epsilon)*best
        checks += 1
    return checks


if __name__ == "__main__":
    print(f"PASS: {check_networks()} ladder supports and {check_profiles()} exact/capped/rounded profile cases")
