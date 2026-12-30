"""Independent graph-switching enumeration against the polynomial solver."""

import json
import random
from fractions import Fraction
from itertools import combinations, pairwise, product
from pathlib import Path

from common_tree import (
    QueryCompiler,
    cluster_rows,
    compile_query,
    extremes,
    grouped,
    interval_pass,
    leaf_order,
    literal,
    parse_network,
    result_json,
    solve,
    triple_rows,
)


def random_network(n, rng):
    edges, leaves, serial = [], {}, 0

    def vertex():
        nonlocal serial
        v = "v" + str(serial)
        serial += 1
        return v

    def build(taxa):
        if len(taxa) == 1:
            v = vertex()
            leaves[v] = taxa[0]
            return v
        k = rng.randint(2, min(len(taxa), 5))
        cuts = sorted(rng.sample(range(1, len(taxa)), k - 1))
        parts = [taxa[a:b] for a, b in zip([0] + cuts, cuts + [len(taxa)])]
        if k == 2 and rng.random() < 0.35:
            root = vertex()
            for part in parts:
                edges.append([root, build(part)])
            return root
        p = rng.randrange(k)
        q = k - 1 - p
        root, retic = vertex(), vertex()
        side_parts = (parts[:p], parts[p : p + q])
        for side in side_parts:
            prev = root
            for part in side:
                v = vertex()
                edges.append([prev, v])
                edges.append([v, build(part)])
                prev = v
            edges.append([prev, retic])
        edges.append([retic, build(parts[-1])])
        return root

    taxa = [str(i) for i in range(n)]
    rng.shuffle(taxa)
    root = build(taxa)
    indeg = {}
    for a, b in edges:
        indeg[b] = indeg.get(b, 0) + 1
    costs = {
        v: [rng.randint(-2, 5), rng.randint(-2, 5)] for v, d in indeg.items() if d == 2
    }
    return {"root": root, "edges": edges, "leaves": leaves, "switch_costs": costs}


def canonical_switching(parsed, assignment):
    root, edges, leaves, out, inc = parsed
    children = {v: [] for v in out}
    for a, b in edges:
        if len(inc[b]) == 2 and a != inc[b][assignment[b]]:
            continue
        children[a].append(b)

    def reduce(v):
        if v in leaves:
            return leaves[v]
        subtree = [reduce(w) for w in children[v]]
        subtree = [t for t in subtree if t is not None]
        if not subtree:
            return None
        if len(subtree) == 1:
            return subtree[0]
        assert len(subtree) == 2
        return tuple(sorted(subtree, key=repr))

    return reduce(root)


def restriction(tree, triple):
    if isinstance(tree, str):
        return (1 << triple.index(tree)) if tree in triple else 0

    # Extract the closest pair directly from the phylogenetic tree.
    def clades(t):
        if isinstance(t, str):
            subset = frozenset([triple.index(t)]) if t in triple else frozenset()
            return subset, [subset]
        a, aa = clades(t[0])
        b, bb = clades(t[1])
        union = a | b
        return union, aa + bb + [union]

    support, sets = clades(tree)
    code = sum(1 << x for x in support)
    if code < 7:
        return code
    for pair, code in (
        (frozenset((0, 1)), 7),
        (frozenset((0, 2)), 8),
        (frozenset((1, 2)), 9),
    ):
        if pair in sets:
            return code
    raise AssertionError("A binary three-taxon tree has a resolved pair.")


def canonical(tree):
    if isinstance(tree, str):
        return tree
    return tuple(sorted((canonical(t) for t in tree), key=repr))


def clusters(tree):
    result = set()

    def walk(t):
        if isinstance(t, str):
            C = frozenset([t])
        else:
            C = walk(t[0]) | walk(t[1])
        result.add(C)
        return C

    walk(tree)
    return result


def truth_tables(block, costs, parsed, variables):
    cases = []
    for bits in product((0, 1), repeat=len(variables)):
        assignment = dict(zip(variables, bits))
        tree = canonical_switching(parsed, {v[1]: b for v, b in assignment.items()})
        cost = sum((costs[v][b] for v, b in assignment.items()), Fraction(0))
        cases.append((assignment, tree, cost, clusters(tree)))
    ends = extremes(block)
    candidates = cases[0][3] | cases[-1][3]
    assert candidates == set().union(*(case[3] for case in cases))
    changes = {v: set() for v in variables}
    for source in (0, 1):
        tables = interval_pass(ends, source)
        order = leaf_order(ends[source])
        groups = dict(grouped(ends, source))
        assert groups.keys() == tables[source].keys()
        for key, entries in groups.items():
            assert literal(key, *entries) == literal(key, *tables)
        keys = set()
        for key in tables[source]:
            C = frozenset(order[slice(*key)])
            keys.add(C)
            vertex, offset = literal(key, *tables)
            if vertex is not None:
                changes[vertex].add(C)
            for bits, _, _, all_clades in cases:
                assert (bits.get(vertex, 0) ^ offset) == int(C in all_clades)
        assert keys == cases[-source][3]
    for family in changes.values():
        if not family:
            continue

        def crosses(a, b):
            return bool(a & b) and bool(a - b) and bool(b - a)

        assert any(
            crosses(a, b) and all(crosses(a, c) or crosses(b, c) for c in family)
            for a in family
            for b in family
        )
    return cases


def enumerate_network(data, index):
    block, costs, parsed = parse_network(data, index)
    variables = sorted(costs)
    fast = QueryCompiler(block)
    minimum = {}
    checks = 0
    for assignment, tree, cost, _ in truth_tables(block, costs, parsed, variables):
        minimum[tree] = min(minimum.get(tree, cost), cost)
        for triple in combinations(sorted(data["leaves"].values()), 3):
            support, (v, a, b) = compile_query(block, triple)
            assert (v, a, b) == fast.query(triple)
            assert support == 7
            state = b if assignment.get(v, 0) else a
            assert state == restriction(tree, triple)
            checks += 1
    return minimum, checks


def verify_walk(group, result, method):
    parsed = [parse_network(net, i) for i, net in enumerate(group)]
    rows = cluster_rows if method == "clusters" else triple_rows
    edges = set()
    for (a, x), (b, y), meta in rows(parsed, set()):
        parity = x ^ y
        key = json.dumps(meta, sort_keys=True)
        edges.add((a, b, parity, key))
        edges.add((b, a, parity, key))
    walk = result["obstruction"]
    assert walk and walk[0]["u"] == walk[-1]["v"]
    assert all(a["v"] == b["u"] for a, b in pairwise(walk))
    assert sum(e["parity"] for e in walk) % 2 == 1
    for e in walk:
        meta = {k: v for k, v in e.items() if k not in {"u", "v", "parity"}}
        key = json.dumps(meta, sort_keys=True)
        assert (e["u"], e["v"], e["parity"], key) in edges


def check_group(group, enumerated=None):
    if enumerated is None:
        enumerated = [enumerate_network(net, i)[0] for i, net in enumerate(group)]
    common = set.intersection(*(set(values) for values in enumerated))
    for method in ("clusters", "triples"):
        result = solve({"networks": group}, method)
        assert result["compatible"] == bool(common)
        if method == "clusters":
            n = len(group[0]["leaves"])
            assert result["equations"] == 4 * (2 * n - 1) * (len(group) - 1)
        if not common:
            verify_walk(group, result, method)
            continue
        optimum = min(sum(values[t] for values in enumerated) for t in common)
        assert result["common_tree_count"] == len(common)
        assert Fraction(result["minimum_total_switch_cost"]) == optimum
        output = canonical(result["common_tree"])
        assert canonical(json.loads(result_json(result))["common_tree"]) == output
        assert output in common
        _, costs, parsed = parse_network(result["common_network"])
        names = [v[1] for v in costs]
        recovered = {
            canonical_switching(parsed, dict(zip(names, bits, strict=True)))
            for bits in product((0, 1), repeat=len(names))
        }
        assert recovered == common
        total = Fraction(0)
        for i, (net, choice) in enumerate(
            zip(group, result["switchings"], strict=True)
        ):
            _, costs, parsed = parse_network(net, i)
            assert set(choice) == {v[1] for v in costs}
            assert canonical_switching(parsed, choice) == output
            total += sum(costs[v][choice[v[1]]] for v in costs)
            fixed = result["fixed_switches"][i]
            names = [v[1] for v in costs]
            possible = {k: set() for k in names}
            for bits in product((0, 1), repeat=len(names)):
                switch = dict(zip(names, bits, strict=True))
                shared = canonical_switching(parsed, switch) in common
                assert shared == all(switch[k] == z for k, z in fixed.items())
                if shared:
                    for k in names:
                        possible[k].add(switch[k])
            assert set(fixed) == {k for k, x in possible.items() if len(x) == 1}
        assert total == optimum
    return common


def worked_example():
    def network(left, right, cost):
        edges = [["root", "L"], ["root", "R"]]
        for name, (first, second, bottom) in [("L", left), ("R", right)]:
            low, high, h = name + "0", name + "1", name + "h"
            edges.extend(
                [
                    [name, low],
                    [name, high],
                    [low, h],
                    [high, h],
                    [low, first],
                    [high, second],
                    [h, bottom],
                ]
            )
        return {
            "root": "root",
            "leaves": {x: x for x in "abcdef"},
            "edges": edges,
            "switch_costs": {"Rh": [0, cost]},
        }

    pair = [network("abc", "def", 4), network("acb", "edf", 3)]
    assert len(check_group(pair)) == 2
    answer = solve({"networks": pair})
    assert answer["fixed_switches"] == [{"Lh": 1}, {"Lh": 1}]
    assert answer["switchings"] == [{"Lh": 1, "Rh": 0}, {"Lh": 1, "Rh": 1}]
    assert answer["minimum_total_switch_cost"] == "3"


def regressions():
    worked_example()
    triangle = {
        "root": "r",
        "leaves": {"a": "a", "b": "b"},
        "edges": [["r", "s"], ["r", "h"], ["s", "h"], ["s", "b"], ["h", "a"]],
        "switch_costs": {"h": ["-3/7", "-8/11"]},
    }
    assert len(check_group([triangle])) == 1
    # Each input excludes a different rooted triple.
    triplets = []
    for x, y, z in (("a", "b", "c"), ("b", "c", "a"), ("c", "a", "b")):
        triplets.append(
            {
                "root": "r",
                "leaves": {x: x, y: y, z: z},
                "edges": [
                    ["r", "s"],
                    ["r", "t"],
                    ["s", x],
                    ["t", y],
                    ["s", "h"],
                    ["t", "h"],
                    ["h", z],
                ],
                "switch_costs": {"h": ["3/2", "-2/5"]},
            }
        )
    assert all(len(check_group(list(pair))) == 1 for pair in combinations(triplets, 2))
    assert not check_group(triplets)
    fixed = {
        "root": "r",
        "leaves": {"a": "a", "b": "b"},
        "edges": [["r", "a"], ["r", "b"]],
    }
    check_group([triangle, fixed])
    singleton = {"root": "a", "leaves": {"a": "a"}, "edges": []}
    overlap = {
        "root": "r",
        "leaves": {"a": "a", "b": "b"},
        "edges": [
            ["r", "x"],
            ["r", "y"],
            ["x", "h"],
            ["y", "h"],
            ["x", "j"],
            ["y", "j"],
            ["h", "a"],
            ["j", "b"],
        ],
    }
    invalid = [
        [],
        [fixed, singleton],
        [overlap],
        [dict(fixed, leaves={"a": "a", "b": "a"})],
        [dict(fixed, edges=fixed["edges"] + [["r", "a"]])],
        [dict(fixed, edges=[["r", "r"]])],
        [dict(singleton, switch_costs={"a": [1, 2]})],
        [dict(fixed, leaves={"a": "a", "b": "b", "r": "x"})],
        [dict(triangle, switch_costs={"h": [1]})],
        [
            dict(
                fixed,
                edges=fixed["edges"] + [["x", "y"], ["y", "x"], ["x", "u"], ["y", "v"]],
                leaves={"a": "a", "b": "b", "u": "u", "v": "v"},
            )
        ],
    ]
    for nets in invalid:
        try:
            solve({"networks": nets})
        except ValueError:
            continue
        raise AssertionError("Invalid network accepted")
    path = Path(__file__).with_name("example.json")
    check_group(json.loads(path.read_text())["networks"])
    # A skew binary tree beyond the default Python recursion depth.
    n = 1600
    comb = {
        "root": "r0",
        "edges": [["r" + str(i), "r" + str(i + 1)] for i in range(n - 2)]
        + [["r" + str(min(i, n - 2)), "x" + str(i)] for i in range(n)],
        "leaves": {"x" + str(i): str(i) for i in range(n)},
    }
    deep = solve({"networks": [comb, comb]})
    assert deep["common_tree_count"] == 1
    assert result_json(deep).endswith("]}")


def run():
    rng = random.Random(20190120)
    networks = [random_network(n, rng) for n in range(1, 9) for _ in range(20)]
    comparisons = signatures = 0
    regressions()
    for n in range(1, 9):
        pool = networks[(n - 1) * 20 : n * 20]
        cases = [[x] for x in pool]
        cases += [[x, x] for x in pool]
        cases += [[pool[i], pool[(i + 1) % 20]] for i in range(20)]
        cases += [[pool[i], pool[(i + 3) % 20], pool[(i + 7) % 20]] for i in range(10)]
        for group in cases:
            enumerated = []
            for i, net in enumerate(group):
                values, count = enumerate_network(net, i)
                enumerated.append(values)
                signatures += count
            check_group(group, enumerated)
            comparisons += 1
    print(
        json.dumps(
            {
                "networks": len(networks),
                "intersection_cases": comparisons,
                "literal_graph_signature_checks": signatures,
                "verified": [
                    "extreme cluster coverage",
                    "literal tables",
                    "gall crossing bounds",
                    "fixed switches",
                    "common display network",
                    "feasibility",
                    "witnesses",
                    "exact distinct-tree count",
                    "signed rational switching-cost minimum",
                    "odd closed-walk obstruction",
                ],
            }
        )
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    run()
