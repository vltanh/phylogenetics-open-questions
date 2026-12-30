"""Cross-check binary generator enumeration, both optimizers and weighted labeling."""

import json
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb
from pathlib import Path
from random import Random

import chain
from triplet_dp import (
    CORES,
    build,
    coefficient_table,
    displayed_triplets,
    optimize,
    probe,
    topological_order,
    validate_graph,
    weak_compositions,
)

ROOT = Path(__file__).resolve().parents[1]


def compositions(n):
    if n == 0:
        yield ()
        return
    for a in range(1, n + 1):
        for rest in compositions(n - a):
            yield (a,) + rest


def independent_core_enumeration():
    found = set()
    for sinks in (1, 2):
        kinds = ["T"] * sinks + ["R"] * (2 - sinks) + ["S"] * sinks
        for tail in set(permutations(kinds)):
            types = ("O",) + tail
            n = len(types)
            incoming = [0] + [1 if t == "T" else 2 for t in tail]
            outgoing = [2 if t in ("O", "T") else 1 if t == "R" else 0 for t in types]

            def connected(edges, removed, n=n):
                vertices = set(range(n)) - {removed}
                seen = set()
                todo = [min(vertices)]
                while todo:
                    u = todo.pop()
                    if u in seen:
                        continue
                    seen.add(u)
                    for a, b in edges:
                        if removed in (a, b):
                            continue
                        if a == u:
                            todo.append(b)
                        if b == u:
                            todo.append(a)
                return seen == vertices

            def accept(edges, n=n, types=types):
                if not all(connected(edges, v) for v in range(n)):
                    return
                keys = []
                for ren_tail in permutations(range(1, n)):
                    ren = (0,) + ren_tail
                    newtypes = [""] * n
                    for old, new in enumerate(ren):
                        newtypes[new] = types[old]
                    keys.append(
                        (
                            tuple(newtypes),
                            tuple(sorted((ren[a], ren[b]) for a, b in edges)),
                        )
                    )
                found.add(min(keys))

            def rec(v, remaining, edges, n=n, outgoing=outgoing):
                if v == n:
                    if not any(remaining):
                        accept(edges)
                    return
                if remaining[v]:
                    return
                for targets in combinations_with_replacement(
                    range(v + 1, n), outgoing[v]
                ):
                    rem = remaining.copy()
                    for w in targets:
                        rem[w] -= 1
                    if min(rem) >= 0:
                        rec(v + 1, rem, edges + [(v, w) for w in targets])

            rec(0, incoming, [])
    expected = set()
    for core in CORES[1:]:
        types = tuple(
            "O"
            if v == 0
            else "S"
            if v in core.sinks
            else "R"
            if sum(y == v for _, y in core.edges) == 2
            else "T"
            for v in range(core.vertices)
        )
        keys = []
        for tail in permutations(range(1, len(types))):
            ren = (0,) + tail
            names = [""] * len(types)
            for before, after in enumerate(ren):
                names[after] = types[before]
            keys.append(
                (tuple(names), tuple(sorted((ren[a], ren[b]) for a, b in core.edges)))
            )
        expected.add(min(keys))
    assert len(expected) == len(CORES) - 1 and expected == found
    return len(found)


def polynomial(a, b, c, d):
    return d * (comb(a + b + c, 2) + a * (b + c)) + c * (comb(a, 2) + a * b)


def check_hulls():
    cap = 66
    sol = chain.optimize(cap)
    values = [0] * (cap + 1)
    for s in range(1, cap):
        edges = chain.hull(s)
        for a in range(s + 1):
            choice = chain.line(a, s - a)
            assert choice.intercept == max(
                (s - a - b) * (comb(a, 2) + a * b) for b in range(s - a + 1)
            )
        for d in range(1, cap - s + 1):
            choice = chain.query(edges, d)
            best = max(
                polynomial(a, b, s - a - b, d)
                for a in range(s + 1)
                for b in range(s - a + 1)
            )
            assert best == polynomial(choice.a, choice.b, choice.c, d)
    for n in range(3, cap + 1):
        values[n] = max(
            values[d] + polynomial(a, b, n - d - a - b, d)
            for d in range(1, n)
            for a in range(n - d + 1)
            for b in range(n - d - a + 1)
        )
        assert values[n] * comb(n - 1, 3) <= values[n - 1] * comb(n, 3)
    assert values == sol.excess


def check_labeling(sol, n):
    graph = build(sol.plan(n))
    validate_graph(graph)
    actual = displayed_triplets(graph)
    assert len(actual) == sol.count(n)
    support = chain.Support(sol, n)
    ordered = []
    for i, j, k in permutations(range(n), 3):
        seen = (min(i, j), max(i, j), k) in actual
        assert support.accepts(i, j, k) == seen
        if seen:
            ordered.append((i, j, k))
    if n > 9:
        return
    table = chain.SuffixTable(support)
    for key in product([None, *range(n)], repeat=3):
        fixed = [x for x in key if x is not None]
        if len(set(fixed)) != len(fixed):
            continue
        for start in range(max(fixed, default=-1) + 1, n + 1):
            expected = sum(
                all((x >= start if v is None else v == x) for v, x in zip(key, t))
                for t in ordered
            )
            assert expected == table.count(key, start)
    rand = Random(4721 + n)
    jobs = [[], [(0, 1, 2, 0)], [(0, 1, 2, 10**25), (2, 1, 0, 1)]]
    jobs.extend(
        [(*rand.sample(range(n), 3), rand.randrange(9)) for _ in range(2 * n)]
        for _ in range(12)
    )
    for weighted in jobs:
        output = chain.label(sol, n, weighted)
        positions = output["position_by_label"]
        assert sorted(positions) == list(range(n))
        earned = sum(
            w
            for x, y, z, w in weighted
            if (
                min(positions[x], positions[y]),
                max(positions[x], positions[y]),
                positions[z],
            )
            in actual
        )
        assert earned == output["displayed_weight"]
        assert 3 * comb(n, 3) * earned >= sum(w for *_, w in weighted) * len(actual)
        if n <= 6:
            candidates = list(permutations(range(n)))

            def score(order, weighted=weighted):
                slot = {v: i for i, v in enumerate(order)}
                return sum(
                    w
                    for x, y, z, w in weighted
                    if (min(slot[x], slot[y]), max(slot[x], slot[y]), slot[z]) in actual
                )

            for k in range(n):
                before = sum(map(score, candidates))
                label = positions.index(k)
                best = max(
                    sum(score(p) for p in candidates if p[k] == v) for v in range(n)
                )
                candidates = [p for p in candidates if p[k] == label]
                assert sum(map(score, candidates)) == best
                assert best * (n - k) >= before


def run():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    check_hulls()
    counts = {}
    counts["independently_enumerated_level2_generators"] = (
        independent_core_enumeration()
    )
    tables = [coefficient_table(i) for i in range(len(CORES))]
    artifact = json.loads((ROOT / "checks/coefficients.json").read_text())
    assert json.loads(json.dumps(tables)) == artifact["coefficients"]
    position_checks = 0
    for gi, t in enumerate(tables):
        graph, groups = probe(gi)
        validate_graph(graph)
        retics = sorted(
            {v for _, v in graph.edges if sum(y == v for _, y in graph.edges) == 2}
        )
        assert artifact["probes"][gi] == {
            "name": CORES[gi].name,
            "vertices": graph.vertices,
            "root": graph.root,
            "edges": [list(e) for e in graph.edges],
            "groups": [[graph.leaves[j] for j in group] for group in groups],
            "retics": retics,
            "topo": topological_order(graph),
            "edgeSides": t["edge_sides"],
        }
        triplets = displayed_triplets(graph)

        def count(a, b, c, triplets=triplets):
            return sum(
                (min(x, y), max(x, y), z) in triplets
                for x, y, z in ((a, b, c), (a, c, b), (b, c, a))
            )

        for i in range(len(groups)):
            if i < t["edge_sides"]:
                assert count(*groups[i]) == 1
                position_checks += 1
            for j in range(len(groups)):
                if i == j:
                    continue
                for a, b in combinations(groups[i], 2):
                    for c in groups[j]:
                        expected = 1 + t["two"][i][j]
                        assert count(a, b, c) == expected
                        position_checks += 1
        for i, j, k, q in t["three"]:
            for a, b, c in product(groups[i], groups[j], groups[k]):
                assert count(a, b, c) == q + 1
                position_checks += 1
    counts["probe_position_multiplicity_checks"] = position_checks
    result = optimize(20)
    sol = chain.optimize(20)
    assert result["excess"] == sol.excess
    for n in range(3, 21):
        check_labeling(sol, n)
    counts["compressed_size_vectors_through_20"] = result["vectors"]
    literal = []
    for n in range(1, 21):
        graph = build(result["reconstruct"](n))
        shape = validate_graph(graph)
        actual = len(displayed_triplets(graph))
        assert actual == result["counts"][n]
        literal.append({"n": n, "triplets": actual, **shape})
    counts["literal_attaining_networks_checked"] = len(literal)
    # Exhaustive, uncompressed attachment-chain search. Every candidate is
    # converted to an actual graph and scored by its switchings.
    direct_candidates = 0
    for n in range(2, 6):
        maximum = 0
        for a in range(1, n):
            p = {
                "kind": "tree",
                "children": [result["reconstruct"](a), result["reconstruct"](n - a)],
            }
            maximum = max(maximum, len(displayed_triplets(build(p))))
            direct_candidates += 1
        for gi, t in enumerate(tables):
            m, s = t["edge_sides"], t["sink_sides"]
            d = m + s
            for base in weak_compositions(n - s, d):
                sizes = base[:m] + tuple(a + 1 for a in base[m:])
                if max(sizes) >= n:
                    continue
                if any(sizes[i] + sizes[j] == 0 for i, j in t["parallel"]):
                    continue
                for chains in product(*(tuple(compositions(a)) for a in sizes[:m])):
                    p = {
                        "kind": "blob",
                        "core": gi,
                        "sides": [
                            [result["reconstruct"](a) for a in chain]
                            for chain in chains
                        ],
                        "sinks": [result["reconstruct"](a) for a in sizes[m:]],
                    }
                    graph = build(p)
                    validate_graph(graph)
                    maximum = max(maximum, len(displayed_triplets(graph)))
                    direct_candidates += 1
        assert maximum == result["counts"][n]
    counts["uncompressed_literal_candidates_through_5"] = direct_candidates
    # An independently coded published exact level-1 recurrence is a useful
    # nontrivial regression for the general side-chain compression.
    level1 = optimize(20, 1)["counts"]
    known = [0] * 21
    for n in range(3, 21):
        known[n] = max(
            comb(a, 3) + 2 * comb(a, 2) * (n - a) + a * comb(n - a, 2) + known[n - a]
            for a in range(1, n + 1)
        )
    assert level1 == known
    counts["published_level1_optimum_comparisons"] = 20
    side_checks = 0
    for n in range(9):
        for b in range(13):
            brute = max(
                sum(result["excess"][a] for a in xs)
                + b * sum(a * c for a, c in combinations(xs, 2))
                for xs in compositions(n)
            )
            assert brute == result["side"][n][b]
            side_checks += 1
    counts["exhaustive_side_dp_comparisons"] = side_checks
    print("PASS generator enumeration, literal graphs and coefficients")
    print("PASS full catalogue, chain envelopes, deletion and level-one recurrence")
    print("PASS support queries, suffix counts and weighted conditional labeling")


if __name__ == "__main__":
    run()
