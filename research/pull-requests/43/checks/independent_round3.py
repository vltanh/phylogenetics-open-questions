#!/usr/bin/env python3
"""Integration-side finite audits, independent of the three package checkers.

These are finite mathematical cross-checks, not Lean compilation or proofs of
the general results. No third-party Python packages are required.
"""
from itertools import combinations, product
from collections import deque
import json


def partitions(items, size):
    if not items:
        yield ()
        return
    first, rest = items[0], items[1:]
    for others in combinations(rest, size - 1):
        block = (first,) + others
        left = tuple(x for x in rest if x not in others)
        for remaining in partitions(left, size):
            yield (block,) + remaining


def set_partitions(items):
    if not items:
        yield ()
        return
    first, rest = items[0], items[1:]
    for blocks in set_partitions(rest):
        yield ((first,),) + blocks
        for index in range(len(blocks)):
            yield blocks[:index] + ((first,) + blocks[index],) + blocks[index + 1:]


def star_audit():
    n, r, d, hub = 6, 3, 3, 6
    lam = n - r + 1
    edges = tuple(combinations(range(n), 2))
    edge_bit = {edge: 1 << i for i, edge in enumerate(edges)}
    baseline = 2 * lam * n * d + (d + 1) * n * (r - 1)
    guides = []
    shortest_path_checks = 0
    for center in range(n + 1):
        for blocks in partitions(tuple(x for x in range(n + 1) if x != center), r):
            weighted_edges = [(center, x, 2 * lam) for x in range(n + 1) if x != center]
            weighted_edges += [(x, y, 2) for block in blocks for x, y in combinations(block, 2)]
            # Compute each communication weight from the actual guide graph.
            # Its shortest paths are unique; count every unordered pair once.
            adjacency = [set() for _ in range(n + 1)]
            usage = {}
            for x, y, _ in weighted_edges:
                adjacency[x].add(y)
                adjacency[y].add(x)
                usage[tuple(sorted((x, y)))] = 0
            for source in range(n + 1):
                distance_from_source, parent = {source: 0}, {}
                queue = deque([source])
                while queue:
                    u = queue.popleft()
                    for v in adjacency[u]:
                        if v not in distance_from_source:
                            distance_from_source[v] = distance_from_source[u] + 1
                            parent[v] = u
                            queue.append(v)
                        elif distance_from_source[v] == distance_from_source[u] + 1:
                            assert parent[v] == u, "A shortest path is not unique"
                assert len(distance_from_source) == n + 1
                for target in range(source + 1, n + 1):
                    v = target
                    while v != source:
                        u = parent[v]
                        usage[tuple(sorted((u, v)))] += 1
                        v = u
                    shortest_path_checks += 1
            for x, y, weight in weighted_edges:
                assert 2 * usage[tuple(sorted((x, y)))] == weight
            base = sum(w * (d if hub in (x, y) else d + 1) for x, y, w in weighted_edges)
            spoke_mask = sum(edge_bit[tuple(sorted((x, y)))] for x, y, w in weighted_edges
                             if hub not in (x, y) and w == 2 * lam)
            inner_mask = sum(edge_bit[tuple(sorted((x, y)))] for x, y, w in weighted_edges
                             if hub not in (x, y) and w == 2)
            guides.append((center, weighted_edges, base, spoke_mask, inner_mask))
    guide_count = 0
    for graph in range(1 << len(edges)):
        hub_costs, other_costs = [], []
        factor = False
        for center, weighted, base, spokes, inside in guides:
            score = base + 2 * lam * (spokes & ~graph).bit_count() + 2 * (inside & ~graph).bit_count()
            if center == hub:
                hub_costs.append(score)
                assert score == baseline + 2 * (inside & ~graph).bit_count()
                factor |= (inside & ~graph) == 0
            else:
                other_costs.append(score)
                assert score >= baseline + 2 * n * (n - r)
            guide_count += 1
        assert max(hub_costs) < min(other_costs)
        assert (min(hub_costs + other_costs) == baseline) == factor

    literal_alignment_count = 0
    metric_count = 0
    samples = (0, (1 << len(edges)) - 1, 0b010101010101010, 0b110001101011001)
    for graph in samples:
        for gap_cost in (2, 3, 11, 503):
            def distance(x, y):
                if x == y:
                    return 0
                if x in (None, hub) or y in (None, hub):
                    return gap_cost
                return gap_cost + 1 + int(not (graph & edge_bit[tuple(sorted((x, y)))]))
            symbols = (None,) + tuple(range(n + 1))
            for x, y, z in product(symbols, repeat=3):
                assert distance(x, z) <= distance(x, y) + distance(y, z)
                metric_count += 1
            if gap_cost not in (2, d):
                continue
            for blocks in set_partitions(tuple(range(n + 1))):
                columns = [{x: (x if x in block else None) for x in range(n + 1)} for block in blocks]
                pair_score = {(x, y): sum(distance(column[x], column[y]) for column in columns)
                              for x in range(n + 1) for y in range(n + 1)}
                for center, weighted, base, spokes, inside in guides:
                    score = sum(w * pair_score[x, y] for x, y, w in weighted)
                    canonical = sum(w * distance(x, y) for x, y, w in weighted)
                    assert score >= canonical
                    shifted_base = base + (gap_cost - d) * (2 * lam * n + n * (r - 1))
                    assert canonical == shifted_base + 2 * lam * (spokes & ~graph).bit_count() + 2 * (inside & ~graph).bit_count()
                    literal_alignment_count += 1
    return {"graphs": 1 << len(edges), "guide_comparisons": guide_count,
            "literal_alignment_guide_pairs": literal_alignment_count,
            "metric_triangle_checks": metric_count,
            "guide_shortest_paths": shortest_path_checks,
            "graph_audit_D": d, "column_audit_D": [2, 3],
            "metric_audit_D": [2, 3, 11, 503]}


def pruning_audit():
    graphs = switchings = decisions = 0
    for n in range(2, 7):
        options = [list(combinations(range(v), 1)) + list(combinations(range(v), 2))
                   for v in range(1, n)]
        for parents in product(*options):
            outgoing = [set() for _ in range(n)]
            for v, predecessors in enumerate(parents, 1):
                for u in predecessors:
                    outgoing[u].add(v)
            leaves = {v for v in range(n) if not outgoing[v]}
            pruned_sets = []
            for choice in product(*parents):
                live = set(leaves)
                for v in range(n - 1, 0, -1):
                    if v in live:
                        live.add(choice[v - 1])
                pruned_sets.append(set(range(n)) - live)
                switchings += 1
            interior = sorted(set(range(1, n)) - leaves)
            for bits in product((False, True), repeat=len(interior)):
                forbidden = {v for v, chosen in zip(interior, bits) if chosen}
                reached = {0}
                for v, predecessors in enumerate(parents, 1):
                    if v not in forbidden and any(u in reached for u in predecessors):
                        reached.add(v)
                assert (leaves <= reached) == any(forbidden <= p for p in pruned_sets)
                decisions += 1
            graphs += 1
    return {"ranked_rooted_DAGs": graphs, "literal_switchings": switchings,
            "forbidden_set_decisions": decisions, "maximum_vertices": 6}


if __name__ == "__main__":
    print(json.dumps({"status": "passed", "star_guides": star_audit(),
                      "joint_pruning": pruning_audit(), "Lean_compilation": "not run"}, indent=2))
