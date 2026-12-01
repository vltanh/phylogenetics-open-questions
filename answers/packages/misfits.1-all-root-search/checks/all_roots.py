#!/usr/bin/env python3
"""Exact all-edge MISFITS root search with integer primal/dual certificates.

The input supplies the two binary components of one distinguished unrooted
edge; leaf labels are zero-based taxon indices. Sources and targets contain
DNA patterns and nonnegative integer multiplicities. target_mode='exact'
uses balanced margins; 'capacity' permits unused target slots through a
zero-cost slack source.
The likelihood fit and choice of surplus/deficit counts are inputs, not refit.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path


DNA = {"A": 0, "C": 1, "G": 2, "T": 3}


def tree(value):
    if isinstance(value, int) and not isinstance(value, bool) and value >= 0:
        return value
    if isinstance(value, list) and len(value) == 2:
        return (tree(value[0]), tree(value[1]))
    raise ValueError("A component is a taxon index or a binary pair of components")


def leaves(t):
    stack, out = [t], []
    while stack:
        x = stack.pop()
        if isinstance(x, int):
            out.append(x)
        else:
            stack.extend(reversed(x))
    return out


def merge(left, right):
    a, s = left
    b, t = right
    common = s & t
    return (a + b + (not common), common if common else s | t)


def stem(summary, zero=0):
    a, states = summary
    return a + (not (states & (1 << zero)))


@dataclass(frozen=True)
class Cache:
    summary: tuple[int, int]
    left: Cache | None = None
    right: Cache | None = None


def compile_tree(t, character):
    """One postorder pass, with no Python recursion in the traversal."""
    stack, values = [(t, False)], []
    while stack:
        node, visited = stack.pop()
        if isinstance(node, int):
            values.append(Cache((0, 1 << character[node])))
        elif not visited:
            stack.append((node, True))
            stack.append((node[1], False))
            stack.append((node[0], False))
        else:
            b, a = values.pop(), values.pop()
            values.append(Cache(merge(a.summary, b.summary), a, b))
    assert len(values) == 1
    return values[0]


def scan(cache, outside):
    """The cached preorder traversal proved in Scan.lean."""
    stack, result = [(cache, outside)], []
    while stack:
        node, out = stack.pop()
        merged = merge(node.summary, out)
        result.append((merged[0], stem(merged), merged[1]))
        if node.left is not None:
            assert node.right is not None
            stack.append((node.right, merge(node.left.summary, out)))
            stack.append((node.left, merge(node.right.summary, out)))
    return result


def all_costs(left, right, character):
    a, b = compile_tree(left, character), compile_tree(right, character)
    values = scan(a, b.summary) + scan(b, a.summary)[1:]
    return [(f"e{k}", *value) for k, value in enumerate(values)]


def hungarian(cost):
    """Exact integer square assignment, returning a matching and dual potentials.

    This is the classical shortest-augmenting-path Hungarian algorithm.
    Certificate validation below does not trust this implementation.
    """
    n = len(cost)
    if any(len(row) != n for row in cost):
        raise ValueError("The assignment matrix must be square")
    if n == 0:
        return [], [], []
    u, v, p, way = [0] * (n + 1), [0] * (n + 1), [0] * (n + 1), [0] * (n + 1)
    for i in range(1, n + 1):
        p[0], j0 = i, 0
        minv, used = [None] * (n + 1), [False] * (n + 1)
        while True:
            used[j0] = True
            i0, delta, j1 = p[j0], None, None
            for j in range(1, n + 1):
                if not used[j]:
                    cur = cost[i0 - 1][j - 1] - u[i0] - v[j]
                    if minv[j] is None or cur < minv[j]:
                        minv[j], way[j] = cur, j0
                    if delta is None or minv[j] < delta:
                        delta, j1 = minv[j], j
            assert delta is not None and j1 is not None
            for j in range(n + 1):
                if used[j]:
                    u[p[j]] += delta
                    v[j] -= delta
                elif minv[j] is not None:
                    minv[j] -= delta
            j0 = j1
            if p[j0] == 0:
                break
        while True:
            j1 = way[j0]
            p[j0] = p[j1]
            j0 = j1
            if j0 == 0:
                break
    match = [0] * n
    for j in range(1, n + 1):
        match[p[j] - 1] = j - 1
    return match, u[1:], v[1:]


def validate_assignment(cost, match, u, v):
    n = len(cost)
    assert len(match) == len(u) == len(v) == n
    assert sorted(match) == list(range(n))
    assert all(u[i] + v[j] <= cost[i][j] for i in range(n) for j in range(n))
    value = sum(cost[i][match[i]] for i in range(n))
    assert value == sum(u) + sum(v)
    return value


def validate_transport(cost, supply, demand, certificate):
    flow = certificate["flow"]
    u, v = certificate["row_potential"], certificate["column_potential"]
    a, b = len(supply), len(demand)
    assert len(flow) == len(u) == a and len(v) == b
    assert all(len(row) == b for row in flow)
    assert all(isinstance(x, int) and x >= 0 for row in flow for x in row)
    assert [sum(row) for row in flow] == supply
    assert [sum(flow[i][j] for i in range(a)) for j in range(b)] == demand
    assert all(u[i] + v[j] <= cost[i][j] for i in range(a) for j in range(b))
    value = sum(flow[i][j] * cost[i][j] for i in range(a) for j in range(b))
    assert value == sum(s * p for s, p in zip(supply, u)) + sum(d * p for d, p in zip(demand, v))
    assert value == certificate["value"]
    return value


def solve_transport(cost, supply, demand):
    """Exact capacity-aware successive shortest augmenting paths.

    Each phase uses Bellman--Ford on the residual network and sends the whole
    bottleneck capacity. Counts are never expanded into individual copies.
    Worst-case phase bound is total integer mass N; no strongly polynomial
    runtime claim is made for this simple reference primitive.
    """
    a, b, mass = len(supply), len(demand), sum(supply)
    if mass != sum(demand):
        raise ValueError("Supply and demand totals differ")
    source, sink, vertices = a + b, a + b + 1, a + b + 2
    arcs = []

    def add_edge(x, y, capacity, price):
        index = len(arcs)
        arcs.append([x, y, capacity, price])
        arcs.append([y, x, 0, -price])
        return index

    for i, count in enumerate(supply):
        add_edge(source, i, count, 0)
    middle = [[add_edge(i, a + j, mass + 1, cost[i][j]) for j in range(b)] for i in range(a)]
    for j, count in enumerate(demand):
        add_edge(a + j, sink, count, 0)

    def shortest(start):
        distance = [0] * vertices if start is None else [None] * vertices
        if start is not None:
            distance[start] = 0
        predecessor = [None] * vertices
        for iteration in range(vertices):
            changed = False
            for k, (x, y, cap, price) in enumerate(arcs):
                if cap > 0 and distance[x] is not None:
                    candidate = distance[x] + price
                    if distance[y] is None or candidate < distance[y]:
                        distance[y], predecessor[y], changed = candidate, k, True
            if not changed:
                return distance, predecessor
        raise AssertionError("A negative residual cycle invalidates the solver")

    sent, phases = 0, 0
    while sent < mass:
        distance, predecessor = shortest(source)
        assert distance[sink] is not None
        path, vertex, amount = [], sink, mass - sent
        while vertex != source:
            k = predecessor[vertex]
            assert k is not None
            path.append(k)
            amount = min(amount, arcs[k][2])
            vertex = arcs[k][0]
        for k in path:
            arcs[k][2] -= amount
            arcs[k ^ 1][2] += amount
        sent, phases = sent + amount, phases + 1
    distance, _ = shortest(None)
    u, v = [-distance[i] for i in range(a)], [distance[a + j] for j in range(b)]
    flow = [[arcs[middle[i][j] ^ 1][2] for j in range(b)] for i in range(a)]
    value = sum(flow[i][j] * cost[i][j] for i in range(a) for j in range(b))
    certificate = {"value": value, "flow": flow, "augmentations": phases,
                   "row_potential": u, "column_potential": v}
    validate_transport(cost, supply, demand, certificate)
    return certificate


def solve(data):
    if not isinstance(data.get("edge"), list) or len(data["edge"]) != 2:
        raise ValueError("edge must contain the two binary components")
    left, right = map(tree, data["edge"])
    taxa = leaves(left) + leaves(right)
    if sorted(taxa) != list(range(len(taxa))) or len(taxa) < 2:
        raise ValueError("Each taxon 0,...,n-1 must occur exactly once; n>=2")
    sources, targets = data["sources"], data["targets"]
    if not sources or not targets:
        raise ValueError("Supply at least one source and target type")
    patterns = []
    for entry in sources + targets:
        if not isinstance(entry["mass"], int) or isinstance(entry["mass"], bool) or entry["mass"] < 0:
            raise ValueError("Multiplicities must be nonnegative integers")
        pattern = entry["pattern"].upper()
        if len(pattern) != len(taxa) or any(c not in DNA for c in pattern):
            raise ValueError("Patterns must be gapless DNA strings of length n")
        patterns.append([DNA[c] for c in pattern])
    supply, demand = [e["mass"] for e in sources], [e["mass"] for e in targets]
    real_mass = sum(supply)
    mode = data.get("target_mode", "exact")
    if mode not in ("exact", "capacity"):
        raise ValueError("target_mode must be exact or capacity")
    if mode == "exact" and real_mass != sum(demand):
        raise ValueError("Exact demand totals must equal the source total")
    if mode == "capacity" and real_mass > sum(demand):
        raise ValueError("Insufficient destination capacity")
    a, b = len(sources), len(targets)
    tables, base = {}, [[0] * b for _ in range(a)]
    individual = [[0] * b for _ in range(a)]
    for i in range(a):
        for j in range(b):
            diff = [x ^ y for x, y in zip(patterns[i], patterns[a + j])]
            values = all_costs(left, right, diff)
            for root, unrooted, count, _ in values:
                tables.setdefault(root, [[0] * b for _ in range(a)])[i][j] = count
                assert unrooted == values[0][1]
            base[i][j] = values[0][1]
            individual[i][j] = base[i][j] + (0 not in diff)
            assert individual[i][j] == min(value[2] for value in values)
    slack = sum(demand) - real_mass if mode == "capacity" else 0
    if slack:
        supply.append(slack)
        for cost in tables.values():
            cost.append([0] * b)
        base.append([0] * b)
        individual.append([0] * b)
    results = []
    for root, cost in tables.items():
        cert = solve_transport(cost, supply, demand)
        results.append({"root": root, "cost_matrix": cost, **cert})
    lower = solve_transport(base, supply, demand)["value"]
    individual_lower = solve_transport(individual, supply, demand)["value"]
    best = min(r["value"] for r in results)
    assert all(lower <= r["value"] <= lower + real_mass for r in results)
    assert all(individual_lower <= r["value"] <= individual_lower + real_mass for r in results)
    return {"question": "misfits.1", "taxa": len(taxa), "mass": real_mass,
            "target_mode": mode, "slack_source_index": a if slack else None,
            "transport_supply": supply, "transport_demand": demand,
            "base_cost_matrix": base, "unrooted_lower_bound": lower,
            "individual_root_cost_matrix": individual,
            "individual_root_lower_bound": individual_lower,
            "minimum": best,
            "optimal_roots": [r["root"] for r in results if r["value"] == best],
            "roots": results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = json.dumps(solve(json.loads(args.input.read_text())), indent=2) + "\n"
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
