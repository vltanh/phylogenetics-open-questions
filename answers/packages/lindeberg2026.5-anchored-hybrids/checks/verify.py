"""Independent LCA, hybrid and block checks on synthetic DAGs."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from anchored import anchored_network
from coloring import (coloring_network, encode_graph, optimize_graph, partial_instance,
                      vertex_row)
from verifier import costs, parse_graph, positive_reach, verify


def subsets(values):
    values = tuple(values)
    for size in range(len(values) + 1):
        yield from combinations(values, size)


def descendant_matrix(vertices, arcs):
    below = {(p, q) for p, q in arcs} | {(v, v) for v in vertices}
    for m in vertices:
        pred = {p for p, q in below if q == m}
        succ = {q for p, q in below if p == m}
        below.update((p, q) for p in pred for q in succ)
    return below


def block_hybrid_counts(vertices, arcs):
    incoming = Counter(q for _, q in arcs)
    hybrids = {v for v, degree in incoming.items() if degree > 1}
    neighbors = {v: set() for v in vertices}
    for a, b in arcs:
        neighbors[a].add(b)
        neighbors[b].add(a)
    positions, unfinished, sizes = {}, [], []

    def dfs(v, parent):
        positions[v] = len(positions)
        low = positions[v]
        for w in sorted(neighbors[v]):
            if w == parent:
                continue
            if w in positions:
                if positions[w] < positions[v]:
                    unfinished.append((v, w))
                    low = min(low, positions[w])
            else:
                unfinished.append((v, w))
                subtree_low = dfs(w, v)
                low = min(low, subtree_low)
                if subtree_low >= positions[v]:
                    block = set()
                    while unfinished:
                        edge = unfinished.pop()
                        block.update(edge)
                        if edge == (v, w):
                            break
                    sizes.append(len(block & hybrids))
        return low

    for v in vertices:
        if v not in positions:
            dfs(v, None)
    return len(hybrids), max(sizes, default=0)


def check_constructed(parents, leaf_rows, stats):
    result = anchored_network(parents, leaf_rows)
    arcs = result["edges"]
    vertices = sorted({v for edge in arcs for v in edge})
    below = descendant_matrix(vertices, arcs)
    graph_leaves = set(vertices) - {p for p, _ in arcs}
    assert graph_leaves == set(result["leaves"])
    assert all((result["root"], q) in below for q in vertices)
    lca_cache = {}
    for edge in result["strict_lca_relation"]:
        for label in edge:
            if label in lca_cache:
                continue
            common = {a for a in vertices if all((a, x) in below for x in label)}
            lowest = {a for a in common if not any(b != a and (a, b) in below for b in common)}
            assert len(lowest) == 1
            lca_cache[label] = next(iter(lowest))
        left, right = (lca_cache[label] for label in edge)
        assert (right, left) in below and left != right
        stats["raw_strict_comparisons_checked"] += 1

    for leaf, entries in leaf_rows.items():
        assert {i for i in parents if (("row", i), ("leaf", leaf)) in below} == set(entries)
    total, level = block_hybrid_counts(vertices, arcs)
    assert verify(*parse_graph(result), network=True) == (total, level)
    assert total == result["minimum_hybrid_vertices"]
    if result["minimum_maximum_block_hybrids"] is not None:
        assert level == result["minimum_maximum_block_hybrids"]
        stats["antichain_block_instances"] += 1
    stats["constructed_instances"] += 1


def lower_bounds(vertices, rows, arcs, stats):
    below = descendant_matrix(vertices, arcs)
    leaves = set(vertices) - {a for a, _ in arcs}
    members = {v: frozenset(i for i in rows if (i, v) in below) for v in vertices}
    multis = set()
    for x in leaves:
        signature = members[x]
        if not signature or signature in (members[i] for i in rows):
            continue
        multis.add(signature)
        possible = [v for v in vertices if members[v] == signature and (v, x) in below]
        highest = next(v for v in possible
                       if not any(u != v and (u, v) in below for u in possible))
        parents = [u for u, v in arcs if v == highest]
        assert len(parents) > 1 and set().union(*(members[u] for u in parents)) == signature
        stats["highest_hybrid_witnesses"] += 1
    total, level = block_hybrid_counts(vertices, arcs)
    assert (total, level) == costs(vertices, arcs)
    assert total >= len(multis)
    stats["arbitrary_dag_global_bounds"] += 1

    if any(i != j and (i, j) in below for i in rows for j in rows):
        return
    if any(not any((v, i) in below and (v, j) in below for v in vertices)
           for i, j in combinations(rows, 2)):
        return
    components = [{i} for i in rows]
    for signature in multis:
        covered = [group for group in components if group & signature]
        components = [group for group in components if not group & signature]
        components.append(set().union(*covered))
    demand = max((sum(signature <= group for signature in multis) for group in components),
                 default=0)
    assert level >= demand
    stats["pairwise_top_dag_block_bounds"] += 1


def brute_chromatic(vertices, edges):
    for k in range(len(vertices) + 1):
        for f in product(range(k), repeat=len(vertices)):
            colors = dict(zip(vertices, f))
            if all(colors[x] != colors[y] for x, y in edges):
                return k
    raise AssertionError("a loopless graph needs at most one color per vertex")


def check_graph(vertices, edges, stats):
    k = brute_chromatic(vertices, edges)
    instance = encode_graph(vertices, edges)
    solution = optimize_graph(vertices, edges)
    assert all(solution[key] == val for key, val in instance.items())
    assert solution["chromatic_number"] == k
    parsed = parse_graph(json.loads(json.dumps(solution)))
    assert verify(*parsed, network=True, per_block=True, k=k) == (k, k)
    assert block_hybrid_counts(*parsed[:2]) == (k, k)
    _, arcs, leaves, raw, _ = parsed
    assert all(v not in reaches for v, reaches in positive_reach(
        {label for edge in raw for label in edge}, raw).items())
    below = descendant_matrix(parsed[0], arcs)
    signatures = {x: frozenset(i for i in vertices
                              if (("row", vertex_row(i)), ("leaf", x)) in below)
                  for x in vertices}
    assert len(set(signatures.values())) == k
    assert all(signatures[x] != signatures[y] for x, y in edges)
    assert len(leaves) == 3 * len(vertices) + 4
    stats["coloring_instances"] += 1
    if len(vertices) <= 4:
        # Include every compatible row set, even ones unrelated to a color class.
        options = []
        for x in vertices:
            neighbors = {y for y in vertices if (x, y) in edges or (y, x) in edges}
            options.append([frozenset(s) for s in subsets(vertices)
                            if x in s and not neighbors.intersection(s)])
        optimum = len(vertices)
        for m in product(*options):
            optimum = min(optimum, len(set(m)))
            stats["graph_completions"] += 1
        assert optimum == k


def projection(active, below):
    return {(x, y) for x, y in below if x != y and x in active and y in active
            and not any((x, u) in below and (u, y) in below for u in active - {x, y})}


def check_frame(active, arcs, marks, stats):
    parents = {x: {u for u, v in arcs if v == x} for x in active}
    hybrids = {x for x in active if len(parents[x]) > 1}
    for u in active - marks - hybrids:
        assert len(parents[u]) == 1
        a, = parents[u]
        assert a in hybrids
        assert any((u, b) in arcs and {v for v in parents[b] if (a, v) in arcs} == {u}
                   for b in marks | hybrids)
        stats["private_vertices"] += 1
    for u in hybrids - marks:
        views = []
        for cut in [set()] + [{x} for x in active - {u}]:
            reached = {u}
            old = set()
            while reached != old:
                old = reached.copy()
                reached |= {v for x, v in arcs if x in reached and v not in cut}
                reached |= {x for x, v in arcs if v in reached and x not in cut}
            views.append(reached & marks)
        assert any(all(len(view.intersection(t)) >= 2 for view in views)
                   for t in combinations(marks, 3))
        stats["unmarked_hybrids"] += 1
    stats["minimal_frames"] += 1


def check_frames(vertices, arcs, stats):
    below = descendant_matrix(vertices, arcs)
    base, level = block_hybrid_counts(vertices, arcs)
    candidates = {}
    for subset in subsets(vertices):
        active = frozenset(subset)
        projected = projection(active, below)
        cost, local = block_hybrid_counts(active, projected)
        assert descendant_matrix(active, projected) == {
            (x, y) for x, y in below if x in active and y in active}
        if cost <= base and local <= level:
            candidates[active] = (projected, local)
    for group in subsets(vertices):
        marks = frozenset(group)
        between = {v for v in vertices if any((x, v) in below for x in marks)
                   and any((v, x) in below for x in marks)}
        minimal = []
        for active, (thin, local) in candidates.items():
            if marks <= active <= between and local <= len(marks) and not any(
                    smaller < active for smaller in minimal):
                check_frame(active, thin, marks, stats)
                minimal.append(active)
        assert minimal


def rejected(fn, *args, **kwargs):
    try:
        fn(*args, **kwargs)
    except ValueError:
        return
    raise AssertionError("unexpected acceptance")


def check_rejection():
    v = set(range(4))
    leaves = {"a": 1, "b": 2, "c": 3}
    star = [(0, 1), (0, 2), (0, 3)]
    p, q = ("a", "b"), ("b", "c")
    eq = [(p, q), (q, p), (("a",), ("a", "a"))]
    assert verify(v, star, leaves, eq) == (0, 0)
    assert verify(v, star, leaves, [], [(("a",), ("b",))]) == (0, 0)
    rejected(verify, v, star, leaves, [(p, q)])
    rejected(verify, v, star, leaves, [], [(p, q)])
    rejected(verify, v, star, leaves, [(p, ("a",)), (("a",), p)])
    rejected(verify, v, star + [(1, 0)], leaves, [])
    rejected(verify, v, star, {"a": 1, "b": 1}, [])
    rejected(verify, v, star, leaves, [(p, ("z",))])
    # Distinct incomparable common ancestors can prevent a unique LCA.
    diamond = [(0, 2), (0, 3), (1, 2), (1, 3)]
    two = {"a": 2, "b": 3}
    assert verify(v, diamond, two, []) == (2, 2)
    rejected(verify, v, diamond, two, [(("a",), p)])
    rejected(verify, v, diamond, two, [], [(p, ("a",))])
    rejected(verify, v, diamond, two, [], network=True)
    rejected(verify, v, diamond, two, [], k=1)
    rejected(verify, v, diamond, two, [], per_block=True, k=1)
    separated = [(0, 2), (1, 3)]
    rejected(verify, v, separated, two, [(("a",), p)])
    assert verify(v, separated, two, []) == (0, 0)
    assert verify(v, [(0, 2), (1, 2)], two, [], per_block=True, k=1) == (1, 1)
    rejected(anchored_network, {"a": "b", "b": "a"}, {})
    rejected(anchored_network, {"a": "b", "b": None}, {"x": ["a"]})
    rejected(anchored_network, {}, {})
    rejected(partial_instance, ["a"], {"x": ["z"]}, {"x": []})
    rejected(coloring_network, ["x", "y"], [("x", "y")], {"x": 0, "y": 0})
    rejected(encode_graph, ["a"], [("a", "a")])
    rejected(encode_graph, ["a", "a"], [])
    # Nonoptimal colorings also yield valid certificates.
    witness = coloring_network(["x", "y"], [], {"x": 5, "y": 9})
    assert verify(*parse_graph(witness), network=True) == (2, 2)
    assert verify(*parse_graph(anchored_network({}, {"x": []}))) == (0, 0)


if __name__ == "__main__":
    stats = Counter()
    fixtures = sorted((Path(__file__).resolve().parents[1] / "examples").glob("*.json"))
    for source in fixtures:
        spec = json.loads(source.read_text())
        if "vertices" in spec:
            check_graph(spec["vertices"], spec["edges"], stats)
        elif "required" in spec:
            from conflicts_test import check
            check(**spec)
        else:
            check_constructed(spec["parents"], spec["leaf_rows"], stats)
    rng = random.Random(260505)
    for trial in range(160):
        rows = tuple("ABCDEF"[:rng.randint(1, 6)])
        parents = {i: None if trial % 2 else rng.choice([None, *rows[:j]])
                   for j, i in enumerate(rows)}
        signatures = []
        for minimal in subsets(rows):
            closed = set(minimal)
            for i in reversed(rows):
                if i in closed and parents[i] is not None:
                    closed.add(parents[i])
            signatures.append(closed)
        leaf_rows = {str(i): rng.choice(signatures) for i in range(rng.randint(0, 8))}
        check_constructed(parents, leaf_rows, stats)

    small = tuple(range(6))
    for arcs in subsets(combinations(small, 2)):
        lower_bounds(small, (1, 2, 3), arcs, stats)
    larger = tuple(range(11))
    possible = list(combinations(larger, 2))
    for _ in range(200):
        arcs = [edge for edge in possible if rng.random() < 0.18]
        lower_bounds(larger, (1, 3, 5, 7), arcs, stats)
    for n in range(6):
        vertices = tuple("abcde"[:n])
        for edges in subsets(combinations(vertices, 2)):
            check_graph(vertices, edges, stats)
    core_vertices = frozenset(range(5))
    for arcs in subsets(combinations(core_vertices, 2)):
        check_frames(core_vertices, arcs, stats)
    check_frames(frozenset(range(7)), [(0, 2), (1, 2), (2, 3), (3, 4),
                                      (3, 5), (6, 4), (6, 5)], stats)
    check_rejection()
    assert stats["unmarked_hybrids"] and stats["private_vertices"]
    print(json.dumps(dict(stats), indent=2, sort_keys=True))
