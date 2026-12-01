#!/usr/bin/env python3
"""Finite checks for RESEARCH_CHECKPOINT.md, not a Lean verification.

The archived proof is a rediscovery of Qian-Wu-Xie prior work, separate from
the submitted targets. These computations exercise its graph lemmas and
score reduction without claiming them as new results.
"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json


def trees(n):
    current = [((0, n), (1, n), (2, n))]
    for k in range(3, n):
        new, vertex = [], n + k - 2
        for edges in current:
            for edge in edges:
                u, v = edge
                changed = [e for e in edges if e != edge]
                changed += [(min(u, vertex), max(u, vertex)),
                            (min(v, vertex), max(v, vertex)), (k, vertex)]
                new.append(tuple(sorted(changed)))
        current = new
    return current


def adjacency(edges):
    graph = defaultdict(set)
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)
    return graph


def edge_sides(edges, n):
    graph = adjacency(edges)
    sides = {}
    for u, v in edges:
        stack, seen, side = [u], {v}, 0
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            if x < n:
                side |= 1 << x
            stack.extend(graph[x])
        sides[(u, v)] = side
    return sides


def fitch(graph, leaves, ones):
    root = next(x for x in graph if x not in leaves)

    def visit(x, parent):
        if x in leaves:
            return 2 if ones >> x & 1 else 1, 0
        children = [visit(y, x) for y in graph[x] if y != parent]
        mask, cost = children[0]
        for other, subcost in children[1:]:
            overlap = mask & other
            cost += subcost + int(not overlap)
            mask = overlap or mask | other
        return mask, cost

    return visit(root, None)[1]


def restrict_graph(graph, leaves):
    out = {x: set(neighbors) for x, neighbors in graph.items()}
    while True:
        removable = next((x for x in out if x not in leaves and len(out[x]) <= 2), None)
        if removable is None:
            return out
        neighbors = list(out.pop(removable))
        for y in neighbors:
            out[y].remove(removable)
        if len(neighbors) == 2:
            a, b = neighbors
            out[a].add(b)
            out[b].add(a)


def check_small_graphs(report):
    for n in range(5, 8):
        full, leaves = (1 << n) - 1, set(range(n))
        for edges in trees(n):
            graph, sides = adjacency(edges), edge_sides(edges, n)
            for a, b in combinations(range(n), 2):
                cherry = graph[a] == graph[b]
                if cherry:
                    kept = leaves - {a, b}
                    reduced = restrict_graph(graph, kept)
                    for states in range(1 << (n - 2)):
                        ones = sum(((states >> j) & 1) << x for j, x in enumerate(sorted(kept)))
                        assert fitch(graph, leaves, ones | (1 << a)) == fitch(reduced, kept, ones) + 1
                        report["cherry_deletion_score_checks"] += 1
                for k in range(1, (n - 3) // 2 + 1):
                    if cherry:
                        for rest in combinations(sorted(leaves - {a, b}), k - 1):
                            ones = (1 << a) | (1 << b) | sum(1 << x for x in rest)
                            assert fitch(graph, leaves, ones) <= k
                            report["cherry_recognition_positive_checks"] += 1
                        continue
                    side = next(s for s in sides.values()
                                if bool(s >> a & 1) != bool(s >> b & 1)
                                and min(s.bit_count(), (full ^ s).bit_count()) >= 2)
                    chosen = full
                    for block in (side, full ^ side):
                        if block.bit_count() % 2:
                            x = next(x for x in range(n) if block >> x & 1 and x not in (a, b))
                            chosen ^= 1 << x
                    assert chosen.bit_count() >= 2 * (k + 1)
                    selected = adjacency([edge for edge, s in sides.items()
                                          if (s & chosen).bit_count() % 2])
                    assert all(len(selected[x]) == (1 if chosen >> x & 1 else 0) for x in range(n))
                    assert all(len(selected[x]) in (0, 2) for x in graph if x >= n)
                    pairs, used = [], set()
                    for x in range(n):
                        if not chosen >> x & 1 or x in used:
                            continue
                        prev, here = None, x
                        while True:
                            nxt = next(y for y in selected[here] if y != prev)
                            prev, here = here, nxt
                            if here < n:
                                break
                        pairs.append((x, here))
                        used.update((x, here))
                    ia = next(i for i, p in enumerate(pairs) if a in p)
                    ib = next(i for i, p in enumerate(pairs) if b in p)
                    assert ia != ib
                    selected_pairs = [ia, ib] + [i for i in range(len(pairs)) if i not in (ia, ib)][:k - 1]
                    endpoints = [a if a in pairs[i] else b if b in pairs[i] else pairs[i][0]
                                 for i in selected_pairs]
                    ones = sum(1 << x for x in endpoints)
                    assert ones.bit_count() == k + 1
                    assert fitch(graph, leaves, ones) == k + 1
                    report["noncherry_constructed_witnesses"] += 1


def check_cherry_decks(report):
    for n in range(5, 10):
        full, buckets = (1 << n) - 1, Counter()
        for edges in trees(n):
            split_set = frozenset(min(s, full ^ s) for s in edge_sides(edges, n).values()
                                  if min(s.bit_count(), (full ^ s).bit_count()) >= 2)
            cherries = tuple(sorted(s if s.bit_count() == 2 else full ^ s for s in split_set
                                     if min(s.bit_count(), (full ^ s).bit_count()) == 2))
            deleted = []
            for cherry in cherries:
                kept = full ^ cherry
                restriction = frozenset(min(s & kept, kept ^ (s & kept)) for s in split_set
                                        if min((s & kept).bit_count(), (kept ^ (s & kept)).bit_count()) >= 2)
                deleted.append(tuple(sorted(restriction)))
            buckets[(cherries, tuple(deleted))] += 1
        collisions = sum(v > 1 for v in buckets.values())
        if n >= 9:
            assert collisions == 0
        report["cherry_deck_cases"].append({"leaves": n, "trees": sum(buckets.values()),
                                           "collision_classes": collisions,
                                           "max_multiplicity": max(buckets.values())})
        print(report["cherry_deck_cases"][-1], flush=True)


def main():
    report = {"cherry_deletion_score_checks": 0, "cherry_recognition_positive_checks": 0,
              "noncherry_constructed_witnesses": 0, "cherry_deck_cases": []}
    check_small_graphs(report)
    check_cherry_decks(report)
    report.update(status="passed", formal_status="research checkpoint; not a Lean target",
                  proves_uniform_theorem=False)
    Path(__file__).with_name("checkpoint-uniqueness.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
