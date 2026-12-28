"""Independent literal-DAG and cubic-network enumeration, no third-party packages."""

from __future__ import annotations

import json
import random
from itertools import combinations, product
from pathlib import Path

from solver import cubic_network, live_vertices, prepare, prune_avoiding, reachable


def subsets(items):
    items = list(items)
    for mask in range(1 << len(items)):
        yield {v for i, v in enumerate(items) if mask >> i & 1}


def check_general_dags():
    totals = {
        "ranked_dags": 0,
        "literal_switchings": 0,
        "forbidden_sets": 0,
        "constructed_witnesses": 0,
    }
    for n in range(1, 7):
        choices = [
            list(combinations(range(v), 1)) + list(combinations(range(v), 2))
            for v in range(1, n)
        ]
        for incoming_choices in product(*choices):
            arcs = [(u, v) for v, inc in enumerate(incoming_choices, 1) for u in inc]
            out = {v: [] for v in range(n)}
            for u, v in arcs:
                out[u].append(v)
            leaves = [v for v in range(n) if not out[v]]
            pruned_sets = []
            for selected in product(*incoming_choices):
                parent = {v: u for v, u in enumerate(selected, 1)}
                pruned_sets.append(set(range(n)) - live_vertices(parent, leaves))
                totals["literal_switchings"] += 1
            for forbidden in subsets(range(n)):
                expected = any(forbidden <= s for s in pruned_sets)
                reached, _ = reachable(0, out, forbidden)
                criterion = set(leaves) <= reached
                assert criterion == expected, (arcs, forbidden)
                result = prune_avoiding(0, arcs, leaves, forbidden)
                assert result["feasible"] == expected
                if expected:
                    assert forbidden <= set(result["pruned_vertices"])
                    p = result["parent"]
                    assert all((u, v) in arcs for v, u in p.items())
                    assert set(p) == set(range(n)) - {0}
                    totals["constructed_witnesses"] += 1
                totals["forbidden_sets"] += 1
            totals["ranked_dags"] += 1
    return totals


def all_cubic_small():
    for n in (4, 6):
        pairs = list(combinations(range(n), 2))
        for edges in combinations(pairs, 3 * n // 2):
            degree = [0] * n
            for u, v in edges:
                degree[u] += 1
                degree[v] += 1
            if degree == [3] * n:
                yield f"all-labelled-n{n}", n, list(edges)


def extra_graphs():
    yield "parallel-cubic-two-vertex", 2, [(0, 1)] * 3
    yield (
        "cube",
        8,
        [(v, v ^ (1 << j)) for v in range(8) for j in range(3) if v < (v ^ (1 << j))],
    )
    yield (
        "two-K4",
        8,
        list(combinations(range(4), 2)) + list(combinations(range(4, 8), 2)),
    )
    yield (
        "Petersen",
        10,
        (
            [(i, (i + 1) % 5) for i in range(5)]
            + [(i, i + 5) for i in range(5)]
            + [(i + 5, (i + 2) % 5 + 5) for i in range(5)]
        ),
    )


def check_cubic(name, n, edges):
    root, arcs, leaves, ports = cubic_network(n, edges)
    nodes, out, inc, _ = prepare(root, arcs, leaves)
    assert len(nodes) == 3 * n + 2 * len(edges) - 1 == 6 * n - 1
    assert len(arcs) == 6 * n + len(edges) - 2
    for v in nodes:
        kind = v.split(":")[0]
        expected = (
            (0, 2)
            if v == root
            else (1, 0)
            if kind == "l"
            else (2, 1)
            if kind == "r"
            else (1, 2)
        )
        assert (len(inc[v]), len(out[v])) == expected
    for e in range(len(edges)):
        r, l = f"r:{e}", f"l:{e}"
        assert out[r] == [l]
        assert l not in reachable(root, out, {r})[0]
    profiles, switching_count = set(), 0
    for choice in product((0, 1), repeat=len(edges)):
        parent = {v: ps[0] for v, ps in inc.items() if len(ps) == 1}
        for e, b in enumerate(choice):
            v = edges[e][b]
            parent[f"r:{e}"] = f"v:{v}" if ports[v][0] == e else f"b:{v}"
        assert all((u, v) in arcs for v, u in parent.items())
        live = live_vertices(parent, leaves)
        actual = frozenset(v for v in range(n) if f"v:{v}" in live)
        predicted = frozenset(edges[e][b] for e, b in enumerate(choice))
        assert actual == predicted
        assert all(u in actual or v in actual for u, v in edges)
        profiles.add(actual)
        switching_count += 1
    covers, independent = [], []
    for s in subsets(range(n)):
        is_independent = all(not (u in s and v in s) for u, v in edges)
        is_cover = all(u in s or v in s for u, v in edges)
        if is_independent:
            independent.append(s)
        if is_cover:
            covers.append(s)
        result = prune_avoiding(root, arcs, leaves, {f"v:{v}" for v in s})
        assert result["feasible"] == is_independent
    rng = random.Random(20261129 + n)
    for w in (
        [1] * n,
        [0] * n,
        *[[rng.randrange(8) for _ in range(n)] for _ in range(10)],
    ):

        def score(s, w=w):
            return sum(w[v] for v in s)

        assert min(map(score, profiles)) == min(map(score, covers))
        assert max(score(set(range(n)) - p) for p in profiles) == max(
            map(score, independent)
        )
    return {
        "name": name,
        "source_vertices": n,
        "source_edges": len(edges),
        "network_vertices": len(nodes),
        "network_arcs": len(arcs),
        "switchings": switching_count,
        "distinct_marked_survival_profiles": len(profiles),
        "minimum_unit_survivors": min(map(len, profiles)),
        "maximum_unit_pruned": max(n - len(p) for p in profiles),
        "weight_vectors_checked": 12,
        "marked_forbidden_sets": 1 << n,
    }


def main():
    general = check_general_dags()
    cases = [check_cubic(*g) for g in list(all_cubic_small()) + list(extra_graphs())]
    result = {
        "general": general,
        "cubic_cases": cases,
        "cubic_networks": len(cases),
        "cubic_switchings": sum(c["switchings"] for c in cases),
        "cubic_marked_forbidden_sets": sum(c["marked_forbidden_sets"] for c in cases),
        "weighted_optimum_pairs": sum(c["weight_vectors_checked"] for c in cases),
    }
    target = Path(__file__).with_name("verification.json")
    assert json.loads(target.read_text()) == result
    root, arcs, leaves, _ = cubic_network(4, list(combinations(range(4), 2)))
    assert json.loads(Path(__file__).with_name("example.json").read_text()) == {
        "root": root,
        "arcs": [list(edge) for edge in arcs],
        "leaves": leaves,
        "forbidden": ["v:0"],
    }
    print(json.dumps({k: v for k, v in result.items() if k != "cubic_cases"}, indent=2))


if __name__ == "__main__":
    main()
