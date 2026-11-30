#!/usr/bin/env python3
"""Independent path enumeration vs the fast oracle and literal rewrite checker."""
from copy import deepcopy
from itertools import combinations, permutations
import json
from pathlib import Path
import random

from oracle import QuartetOracle, adjacency, PAIRINGS, kernel_mask
from certificates import certify, check_certificate


def path_decision(g, a, b, c, d):
    """DFS all simple a-b paths; independently BFS c-d after deleting one."""
    if {a, b} & {c, d}:
        return False
    def avoids(path):
        seen, todo = {c}, [c]
        for u in todo:
            if u == d:
                return True
            for v in g[u]:
                if v not in path and v not in seen:
                    seen.add(v)
                    todo.append(v)
        return False
    def dfs(u, path):
        if u == b:
            return avoids(path)
        for v in g[u]:
            if v not in path and v not in {c, d} and dfs(v, path | {v}):
                return True
        return False
    return dfs(a, {a})


def tree(n, rng):
    g = [{1}, {0}]
    for _ in range(n - 2):
        edges = [(u, v) for u in range(len(g)) for v in g[u] if u < v]
        u, v = rng.choice(edges)
        w, leaf = len(g), len(g) + 1
        g[u].remove(v)
        g[v].remove(u)
        g.append({u, v, leaf})
        g.append({w})
        g[u].add(w)
        g[v].add(w)
    return g


def add_chord(g, rng):
    g = deepcopy(g)
    edges = [(u, v) for u in range(len(g)) for v in g[u] if u < v]
    (a, b), (c, d) = rng.sample(edges, 2)
    p, q = len(g), len(g) + 1
    for u, v, x in ((a, b, p), (c, d, q)):
        g[u].remove(v)
        g[v].remove(u)
        g[u].add(x)
        g[v].add(x)
    g.append({a, b, q})
    g.append({c, d, p})
    return g


def generator_network(branches, sides, lengths):
    g = [set() for _ in range(branches)]
    for (a, b), length in zip(sides, lengths):
        previous = a
        for _ in range(length):
            vertex, leaf = len(g), len(g) + 1
            g.append({previous, leaf})
            g.append({vertex})
            g[previous].add(vertex)
            previous = vertex
        g[previous].add(b)
        g[b].add(previous)
    return g


def true_cycle(n):
    g = [set() for _ in range(2 * n)]
    for i in range(n):
        for j in ((i - 1) % n, (i + 1) % n, n + i):
            g[i].add(j)
        g[n + i].add(i)
    return g


def replace_bridge_by_diamonds(g, u, v, count):
    g = deepcopy(g)
    g[u].remove(v)
    g[v].remove(u)
    previous = u
    for _ in range(count):
        a, b, c, d = range(len(g), len(g) + 4)
        g.extend(({previous, c, d}, {c, d}, {a, b, d}, {a, b, c}))
        g[previous].add(a)
        previous = b
    g[previous].add(v)
    g[v].add(previous)
    return g


def pendant_leafless_blob(g, u, v):
    g = deepcopy(g)
    g[u].remove(v)
    g[v].remove(u)
    anchor, port, a, b, c, d = range(len(g), len(g) + 6)
    g.extend(({u, v, port}, {anchor, a, b}, {port, c, d}, {port, c, d}, {a, b, d}, {a, b, c}))
    g[u].add(anchor)
    g[v].add(anchor)
    return g


def main():
    rng = random.Random(29112026)
    graphs = []
    for n in range(4, 10):
        graphs.append((f"cycle-{n}", true_cycle(n)))
        for rep in range(4):
            g = tree(n, rng)
            graphs.append((f"tree-{n}-{rep}", g))
            for chords in range(1, 3):
                g = add_chord(g, rng)
                graphs.append((f"random-{n}-{rep}-{chords}", g))
    for lengths in ((1, 1, 2), (2, 2, 2), (1, 2, 4), (4, 1, 1)):
        graphs.append((f"theta-{lengths}", generator_network(2, [(0, 1)] * 3, lengths)))
    k4_sides = list(combinations(range(4), 2))
    graphs.append(("K4-six-sides", generator_network(4, k4_sides, [1] * 6)))
    base = tree(5, rng)
    u, v = next((u, v) for u in range(len(base)) for v in base[u] if u < v)
    graphs.append(("long-diamond-chain", replace_bridge_by_diamonds(base, u, v, 20)))
    graphs.append(("two-diamond-chain", replace_bridge_by_diamonds(base, u, v, 2)))
    graphs.append(("unobserved-pendant-blob", pendant_leafless_blob(base, u, v)))
    tests, certificates, levels, maximum_kernel, long_chain_checks, ordered_checks = 0, 0, {}, 0, 0, 0
    named = {}
    for name, g in graphs:
        fast = QuartetOracle(g)
        levels[fast.level] = levels.get(fast.level, 0) + 1
        maximum_kernel = max(maximum_kernel, fast.stats()["max_kernel_vertices"])
        quartets = list(combinations(fast.taxa, 4))
        for taxa in quartets:
            comparison_graph = base if name == "long-diamond-chain" else g
            expected = sum(1 << i for i, pair in enumerate(PAIRINGS)
                           if path_decision(comparison_graph, *(taxa[j] for j in pair)))
            assert fast.query(taxa) == expected, (name, taxa, expected, fast.query(taxa))
            if name == "long-diamond-chain":
                long_chain_checks += 3
            else:
                tests += 3
        for taxa in permutations(quartets[0]):
            comparison_graph = base if name == "long-diamond-chain" else g
            expected = sum(1 << i for i, pair in enumerate(PAIRINGS)
                           if path_decision(comparison_graph, *(taxa[j] for j in pair)))
            assert fast.query(taxa) == expected, (name, "ordered", taxa)
            ordered_checks += 3
        # Deliberately avoid putting the O(N)-sized trace in the timed query loop.
        for taxa in quartets[:2]:
            for i, pair in enumerate(PAIRINGS):
                terminals = tuple(taxa[j] for j in pair)
                cert = certify(g, terminals)
                answer = check_certificate(g, terminals, cert)
                assert answer == bool(fast.query(taxa) >> i & 1), (name, terminals)
                if cert["end"]["kind"] == "kernel":
                    assert len(cert["end"]["vertices"]) <= 2 * max(1, fast.level) + 2
                bad = deepcopy(cert)
                bad["end"]["answer"] = not bad["end"]["answer"]
                try:
                    check_certificate(g, terminals, bad)
                except ValueError:
                    pass
                else:
                    raise AssertionError("The checker accepted an incorrect answer")
                certificates += 1
        if name in ("K4-six-sides", "long-diamond-chain", "unobserved-pendant-blob"):
            named[name] = fast.stats()
    # Independently test the partition solver against simple-path search on
    # every simple graph with 4 or 5 vertices, including disconnected graphs.
    solver_cases = 0
    for n in (4, 5):
        possible = list(combinations(range(n), 2))
        for bits in range(1 << len(possible)):
            g = adjacency(n, [edge for i, edge in enumerate(possible) if bits >> i & 1])
            expected = sum(1 << i for i, pair in enumerate(PAIRINGS) if path_decision(g, *pair))
            assert kernel_mask(g, range(4)) == expected
            solver_cases += 3
    suppression_cases = 0
    possible = list(combinations(range(4), 2))
    for bits in range(1 << len(possible)):
        original = adjacency(4, [edge for i, edge in enumerate(possible) if bits >> i & 1])
        for p, q in possible:
            expanded = deepcopy(original) + [{p, q}]
            expanded[p].add(4)
            expanded[q].add(4)
            suppressed = deepcopy(original)
            suppressed[p].add(q)
            suppressed[q].add(p)
            for pairing in PAIRINGS:
                assert path_decision(expanded, *pairing) == path_decision(suppressed, *pairing)
                suppression_cases += 1
    result = {"network_instances": len(graphs), "levels": levels,
              "independent_quartet_decisions": tests, "checked_reduction_certificates": certificates,
              "rejected_answer_corruptions": certificates, "exhaustive_small_graph_decisions": solver_cases,
              "ordered_query_decisions": ordered_checks, "exhaustive_suppression_decisions": suppression_cases,
              "long_chain_transport_checks": long_chain_checks,
              "largest_tabulated_kernel": maximum_kernel, "named_cases": named,
              "lean_compilation": "not run; source-reviewed proof draft", "status": "passed"}
    Path(__file__).with_name("results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
