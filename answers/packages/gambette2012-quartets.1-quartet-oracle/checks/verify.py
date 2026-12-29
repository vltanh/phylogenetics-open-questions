"""Independent path enumeration against the quartet oracles and literal rewrite checker."""

import json
import random
from collections import Counter
from copy import deepcopy
from itertools import (
    combinations,
    combinations_with_replacement,
    pairwise,
    permutations,
)
from pathlib import Path

import networkx as nx

from certificates import certify, check_certificate
from cubic import Cubic
from navigation import TreeIndex
from oracle import PAIRINGS, QuartetOracle, adjacency, kernel_mask
from uniform import UniformOracle


def path_decision(g, a, b, c, d):
    """DFS all simple a-b paths. Independently BFS c-d after deleting one."""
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
    g.extend(
        ({u, v, port}, {anchor, a, b}, {port, c, d}, {port, c, d}, {a, b, d}, {a, b, c})
    )
    g[u].add(anchor)
    g[v].add(anchor)
    return g


def marked_graph(edges, marks):
    n = len({v for e in edges for v in e})
    p = [[] for _ in edges]
    for i, (e, j) in enumerate(marks):
        p[e].append((j, n + i))
    lines = []
    for k, (x, y) in enumerate(edges):
        line = [x] + [u for _, u in sorted(p[k])] + [y]
        lines.extend(pairwise(line))
    return adjacency(n + 4, lines), tuple(range(n, n + 4))


def all_marks(size):
    for combo in combinations_with_replacement(range(size), 4):
        counts = Counter(combo)
        if max(counts.values()) <= 2:
            yield tuple((e, j) for e in counts for j in range(counts[e]))


def join_vertex(g, h):
    """Replace one cubic vertex by a second graph minus one cubic vertex."""
    size = len(g)
    k = nx.disjoint_union(g, h)
    arcs = list(zip(k[0], k[size]))
    k.remove_nodes_from([0, size])
    k.add_edges_from(arcs)
    return nx.convert_node_labels_to_integers(k)


def protected(g):
    """Enumerate nontrivial test shores, including complements of singletons."""
    shores = []
    for size in range(2, len(g) + 1):
        for group in combinations(g, size):
            subset = set(group)
            if sum(len(set(g[v]) - subset) for v in group) == 3:
                shores.append(subset)
    return shores


def pocket_test(g, edges, marks, shores, expanded):
    loaded = [set(edges[i]) for i, _ in marks]
    thin = True
    for size in range(2, len(g) + 1):
        for group in combinations(g, size):
            if len(set.union(*(expanded[v] for v in group)) - set(group)) <= 3:
                thin = False
    # In the reverse direction an unprotected shore itself gives a pocket.
    guarded = all(any(edge <= s for edge in loaded) for s in shores)
    assert guarded == thin


def check_cubic(g, rng):
    edges = [(v, u) if rng.randrange(2) else (u, v) for u, v in g.edges]
    rng.shuffle(edges)
    table = Cubic(edges)
    cases = 0
    assignments = list(all_marks(len(edges)))
    if len(g) > 10:
        assignments = rng.sample(assignments, 400)
    if len(g) <= 6:
        shores = protected(g)
    for marks in assignments:
        expanded, terminals = marked_graph(edges, marks)
        if len(g) <= 6:
            pocket_test(g, edges, marks, shores, expanded)
        for pair in PAIRINGS:
            ordered = tuple(marks[i] for i in pair)
            expected = path_decision(expanded, *(terminals[i] for i in pair))
            assert table.check(ordered) == expected, (edges, ordered, expected)
            assert table.check(ordered[2:] + ordered[:2]) == expected
            cases += 1
    return cases


def cube_tests(rng):
    tet = nx.complete_graph(4)
    m = nx.complete_bipartite_graph(3, 3)
    cube = nx.cubical_graph()
    prism = nx.circular_ladder_graph(3)
    mixed = join_vertex(m, tet)
    nested = join_vertex(mixed, prism)
    chain = join_vertex(nested, m)
    graphs = (
        tet,
        prism,
        m,
        cube,
        nx.petersen_graph(),
        mixed,
        nested,
        chain,
        join_vertex(cube, m),
    )
    cases = sum(check_cubic(g, rng) for g in graphs)
    assert len(Cubic(list(prism.edges)).faces) == 1
    assert len(Cubic(list(chain.edges)).faces) >= 3
    return cases


def check_turns(blob):
    """Read every local transfer along a path without using root counters."""
    ids = [u for u, p in enumerate(blob.parts) if p is not None]
    tree = nx.Graph()
    tree.add_nodes_from(range(len(blob.tree)))
    tree.add_edges_from((u, v) for u, adj in enumerate(blob.tree) for v in adj)
    for a, b in combinations(ids, 2):
        path = nx.shortest_path(tree, a, b)
        states = {0}
        for i, u in enumerate(path[1:-1], 1):
            p, q = blob.tree[u][path[i - 1]], blob.tree[u][path[i + 1]]
            states = {
                j
                for x in states
                for j in (0, 1)
                if blob.parts[u].check(((p, x), (q, j), (p, 1 - x), (q, 1 - j)))
            }
        assert states == set(blob.steps(a, b)) == set(blob.steps(b, a))


def network_test(g):
    table = UniformOracle(g)
    for blob in table.tables.values():
        check_turns(blob)
    tests = 0
    for taxa in combinations(table.taxa, 4):
        expected = sum(
            1 << i
            for i, p in enumerate(PAIRINGS)
            if path_decision(g, *(taxa[j] for j in p))
        )
        assert expected == table.query(taxa), (g, taxa, expected, table.query(taxa))
        tests += 3
    return tests


def extra_networks(rng):
    cases = 0
    for h in nx.graph_atlas_g():
        if len(h) < 4 or not nx.is_connected(h) or nx.has_bridges(h):
            continue
        if not all(2 <= d <= 3 for _, d in h.degree()):
            continue
        g = [set(h[v]) for v in range(len(h))]
        ports = [v for v in range(len(h)) if len(g[v]) == 2]
        if len(ports) < 4:
            continue
        for v in ports:
            g[v].add(len(g))
            g.append({v})
        cases += network_test(g)
    for _ in range(100):
        g = tree(rng.randrange(4, 10), rng)
        for _ in range(rng.randrange(1, 11)):
            g = add_chord(g, rng)
        cases += network_test(g)
    return cases


def lower_bound():
    g = adjacency(6, [(0, 4), (1, 4), (4, 5), (2, 5), (3, 5)])
    m = 10
    g = replace_bridge_by_diamonds(g, 4, 1, m)
    g = replace_bridge_by_diamonds(g, 5, 2, m)
    assert UniformOracle(g).query(range(4)) == 1
    touched = set()
    for i in range(m - 1):
        a = 6 + 4 * i + 1
        b = a + 4 * m
        rows = {a, b, a + 3, b + 3}
        assert not rows & touched
        touched |= rows
        k = deepcopy(g)
        for u, v in ((a, b), (b, a)):
            k[u].remove(u + 3)
            k[u + 3].remove(u)
            k[u].add(v + 3)
            k[v + 3].add(u)
        assert {u for u in range(len(g)) if k[u] != g[u]} == rows
        assert UniformOracle(k).query(range(4)) == 2


def navigation_tests(rng):
    for size in (1, 4, 28, 79):
        graph = nx.random_labeled_tree(size, seed=rng)
        for root in {0, size - 1}:
            nav = TreeIndex(graph, root)
            paths = nx.single_source_shortest_path(graph, root)
            for u in graph:
                for k, a in enumerate(reversed(paths[u])):
                    assert nav.climb(u, k) == a
                for v, path in nx.single_source_shortest_path(graph, u).items():
                    if u != v:
                        assert nav.hop(u, v) == path[1]
                    assert nav.distance(u, v) == len(path) - 1
                    assert nav.lca(u, v) == max(
                        set(paths[u]) & set(paths[v]), key=nav.depth.__getitem__
                    )


def command_tests():
    folder = Path(__file__).parent
    value = json.loads((folder / "example.json").read_text())
    g = adjacency(value["n_vertices"], value["edges"])
    expected = json.loads((folder / "example-output.json").read_text())
    for cls in (UniformOracle, QuartetOracle):
        q = cls(g, value["taxa"])
        assert [list(t) for t in q.all_quartets()] == expected["quartets"]
        if cls == QuartetOracle:
            assert q.stats() == expected["statistics"]
        for bad in ((5, 7, 9, 9), (7, 9, 11)):
            try:
                q.query(bad)
            except ValueError:
                pass
            else:
                raise AssertionError("Malformed query accepted")
    t = (5, 7, 9, 11)
    cert = certify(g, t)
    assert check_certificate(g, t, cert)
    for kind in ("bridge", "witness"):
        bad = deepcopy(cert)
        if kind == "bridge":
            bad["steps"][0]["side"] = []
        else:
            bad["end"]["witness"] = [0]
        try:
            check_certificate(g, t, bad)
        except ValueError:
            pass
        else:
            raise AssertionError("Malformed certificate accepted")


def main():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")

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
    tests, certificates, levels, maximum_kernel, long_chain_checks, ordered_checks = (
        0,
        0,
        {},
        0,
        0,
        0,
    )
    named = {}
    for name, g in graphs:
        uniform = UniformOracle(g)
        fast = QuartetOracle(g)
        levels[fast.level] = levels.get(fast.level, 0) + 1
        maximum_kernel = max(maximum_kernel, fast.stats()["max_kernel_vertices"])
        quartets = list(combinations(fast.taxa, 4))
        for taxa in quartets:
            comparison_graph = base if name == "long-diamond-chain" else g
            expected = sum(
                1 << i
                for i, pair in enumerate(PAIRINGS)
                if path_decision(comparison_graph, *(taxa[j] for j in pair))
            )
            assert uniform.query(taxa) == fast.query(taxa) == expected, (
                name,
                taxa,
                expected,
                fast.query(taxa),
            )
            if name == "long-diamond-chain":
                long_chain_checks += 3
            else:
                tests += 3
        for taxa in permutations(quartets[0]):
            comparison_graph = base if name == "long-diamond-chain" else g
            expected = sum(
                1 << i
                for i, pair in enumerate(PAIRINGS)
                if path_decision(comparison_graph, *(taxa[j] for j in pair))
            )
            assert uniform.query(taxa) == fast.query(taxa) == expected, (
                name,
                "ordered",
                taxa,
            )
            ordered_checks += 3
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
            expected = sum(
                1 << i for i, pair in enumerate(PAIRINGS) if path_decision(g, *pair)
            )
            assert kernel_mask(g, range(4)) == expected
            solver_cases += 3
    suppression_cases = 0
    possible = list(combinations(range(4), 2))
    for bits in range(1 << len(possible)):
        original = adjacency(
            4, [edge for i, edge in enumerate(possible) if bits >> i & 1]
        )
        for p, q in possible:
            expanded = deepcopy(original) + [{p, q}]
            expanded[p].add(4)
            expanded[q].add(4)
            suppressed = deepcopy(original)
            suppressed[p].add(q)
            suppressed[q].add(p)
            for pairing in PAIRINGS:
                assert path_decision(expanded, *pairing) == path_decision(
                    suppressed, *pairing
                )
                suppression_cases += 1
    navigation_tests(rng)
    command_tests()
    lower_bound()
    result = {
        "network_instances": len(graphs),
        "levels": levels,
        "independent_quartet_decisions": tests,
        "checked_reduction_certificates": certificates,
        "rejected_answer_corruptions": certificates,
        "exhaustive_small_graph_decisions": solver_cases,
        "ordered_query_decisions": ordered_checks,
        "exhaustive_suppression_decisions": suppression_cases,
        "long_chain_transport_checks": long_chain_checks,
        "largest_tabulated_kernel": maximum_kernel,
        "named_cases": named,
        "extra_network_decisions": extra_networks(rng),
        "marked_cubic_decisions": cube_tests(rng),
        "status": "passed",
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
