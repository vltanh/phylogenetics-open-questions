#!/usr/bin/env python3
"""Compare optimized certificates with independent splits, packing and exact moves."""
from collections import deque
from itertools import combinations
import json
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from quartet_certificates import Tree, attach, certificate, deepest_first


def pairs(graph):
    return sorted((u, v) for u in graph for v in graph[u] if u < v)


def component(graph, source, blocked=None):
    seen = {source}
    if blocked is not None:
        seen.add(blocked)
    stack = [source]
    while stack:
        u = stack.pop()
        for v in graph[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    if blocked is not None:
        seen.remove(blocked)
    return seen


def split_code(graph, labels):
    out = set()
    for u, v in pairs(graph):
        first = component(graph, u, v) & labels
        second = labels - first
        if min(len(first), len(second)) >= 2:
            out.add(min(tuple(sorted(first)), tuple(sorted(second))))
    return tuple(sorted(out))


def add_leaf(graph, label, edge, internal):
    u, v = edge
    copy = {p: set(ns) for p, ns in graph.items()}
    copy[u].remove(v)
    copy[v].remove(u)
    copy[u].add(internal)
    copy[v].add(internal)
    copy[internal] = {u, v, label}
    copy[label] = {internal}
    return copy


def all_trees(n):
    graph = {"i0": set("abc"), "a": {"i0"}, "b": {"i0"}, "c": {"i0"}}
    out = [graph]
    for i in range(3, n):
        leaf = chr(ord("a") + i)
        out = [add_leaf(t, leaf, edge, f"i{i-2}") for t in out for edge in pairs(t)]
    return out


def reattach(graph, endpoint, original, identifier):
    if endpoint is None:
        return original
    u, v = endpoint
    graph[u].remove(v)
    graph[v].remove(u)
    graph[u].add(identifier)
    graph[v].add(identifier)
    graph[identifier] = {u, v}
    return identifier


def neighbors(graph, taxa, spr_only):
    for left, right in pairs(graph):
        cut = {v: set(ns) for v, ns in graph.items()}
        cut[left].remove(right)
        cut[right].remove(left)
        old_sites = []
        for endpoint in (left, right):
            if len(cut[endpoint]) == 2:
                a, b = sorted(cut.pop(endpoint))
                cut[a].remove(endpoint)
                cut[b].remove(endpoint)
                cut[a].add(b)
                cut[b].add(a)
                old_sites.append((a, b))
            else:
                old_sites.append(None)
        pick = (left if old_sites[0] is None else old_sites[0][0])
        lv = component(cut, pick)
        sites_left = [(u, v) for u, v in pairs(cut) if u in lv] or [None]
        sites_right = [(u, v) for u, v in pairs(cut) if u not in lv] or [None]
        for a in sites_left:
            for b in sites_right:
                if spr_only and a != old_sites[0] and b != old_sites[1]:
                    continue
                new = {v: set(ns) for v, ns in cut.items()}
                u = reattach(new, a, left, "join0")
                v = reattach(new, b, right, "join1")
                new[u].add(v)
                new[v].add(u)
                yield split_code(new, taxa)


def distances(adjacency, source):
    queue = deque((source,))
    depths = {source: 0}
    while queue:
        v = queue.popleft()
        for child in adjacency[v]:
            if child not in depths:
                depths[child] = depths[v] + 1
                queue.append(child)
    return depths


def independent_span(graph, taxa):
    taxa = set(taxa)
    spanning = set(taxa)
    for u, v in pairs(graph):
        part = component(graph, u, v)
        if part & taxa and taxa - part:
            spanning.update((u, v))
    return spanning


def check_greedy(rng):
    for case in range(80):
        graph = rng.choice(all_trees(6))
        tree = Tree(pairs(graph))
        candidates = []
        for j in range(rng.randrange(5, 12)):
            seeds = rng.sample(sorted(graph), rng.randrange(1, 4))
            span = independent_span(graph, seeds)
            candidates.append((min(tree.depth[v] for v in span), (j,), span))
        max_count = 0
        for mask in range(1 << len(candidates)):
            packing = [row[2] for j, row in enumerate(candidates) if mask & (1 << j)]
            if all(a.isdisjoint(b) for a, b in combinations(packing, 2)):
                max_count = max(max_count, len(packing))
        assert len(deepest_first(candidates)) == max_count


def gadgets(count):
    # Substitute one labelled four-tip tree for each leaf of a binary backbone.
    base = all_trees(count)[0] if count <= 5 else None
    if base is None:
        base = all_trees(3)[0]
        for i in range(3, count):
            base = add_leaf(base, f"back{i}", pairs(base)[0], f"i{i-2}")
    edges = [[], []]
    stems = {x for x in base if len(base[x]) == 1}
    fixed = [edge for edge in pairs(base) if stems.isdisjoint(edge)]
    for part in edges:
        part.extend(fixed)
    for j, stem in enumerate(sorted(stems)):
        parent, = base[stem]
        a, b, c, d = [f"g{j}{x}" for x in "abcd"]
        r, u, v = [f"g{j}{x}" for x in "ruv"]
        edges[0].extend(((parent, r), (r, u), (r, v), (u, a), (u, b), (v, c), (v, d)))
        edges[1].extend(((parent, r), (r, a), (r, v), (v, u), (v, d), (u, b), (u, c)))
    return Tree(edges[0]), Tree(edges[1])


def quartet_blowup(width):
    shared = [("left_center", "right_center")]
    for label in "abcd":
        parent = f"{label}_root"
        for i in range(width - 2):
            child = f"{label}_internal_{i}"
            shared.extend(((parent, f"{label}_{i}"), (parent, child)))
            parent = child
        shared.extend(((parent, f"{label}_{width - 2}"), (parent, f"{label}_{width - 1}")))
    one = shared + [("left_center" if ch in "ab" else "right_center", ch + "_root") for ch in "abcd"]
    two = shared + [("left_center" if ch in "ac" else "right_center", ch + "_root") for ch in "abcd"]
    return Tree(one), Tree(two)


def check_move_sequence(left, right, report):
    for move in report["moves"]:
        leaf = move["leaf"]
        base, parent, _ = left.without_leaf(leaf)
        left = attach(base, move["regraft_edge"], leaf, parent)
    assert split_code(left.adj, left.leaves) == split_code(right.adj, right.leaves)
    assert report["upper_bound"] == len(report["moves"])


def main():
    rng = random.Random(6)
    check_greedy(rng)
    pairs_checked = 0
    strict_gap = None
    for n in range(3, 7):
        graphs = all_trees(n)
        X = set("abcdef"[:n])
        codes = [split_code(graph, X) for graph in graphs]
        assert len(set(codes)) == len(graphs)
        tbr = {key: set(neighbors(g, X, False)) for key, g in zip(codes, graphs)}
        spr = {key: set(neighbors(g, X, True)) for key, g in zip(codes, graphs)}
        items = [Tree(pairs(g)) for g in graphs]
        subsets = [frozenset(xs) for k in range(3, n + 1) for xs in combinations(sorted(X), k)]
        signatures = [{s: split_code(g, s) for s in subsets} for g in graphs]
        for i, left in enumerate(items):
            dt = distances(tbr, codes[i])
            ds = distances(spr, codes[i])
            for j in range(i, len(items)):
                right = items[j]
                report = certificate(left, right)
                pairs_checked += 1
                br = dt[codes[j]]
                sr = ds[codes[j]]
                assert report["lower_bound"] <= br <= sr <= report["upper_bound"]
                assert report["upper_bound"] <= n - len(report["agreement_set"])
                assert len(report["agreement_set"]) == max(len(s) for s in subsets
                                                           if signatures[i][s] == signatures[j][s])
                for graph, side in ((left.adj, "left"), (right.adj, "right")):
                    qs = report[f"quartet_packing_{side}"]
                    spans = [independent_span(graph, q) for q in qs]
                    assert all(a.isdisjoint(b) for a, b in combinations(spans, 2))
                    assert all(signatures[i][frozenset(q)] != signatures[j][frozenset(q)] for q in qs)
                check_move_sequence(left, right, report)
                if strict_gap is None and br == 1 and sr == report["upper_bound"] == 2:
                    strict_gap = {"left": left.edges(), "right": right.edges(),
                                  "tbr": br, "uspr": sr}
    assert strict_gap is not None
    for count in (3, 4, 8):
        left, right = gadgets(count)
        result = certificate(left, right)
        assert result["lower_bound"] == result["upper_bound"] == count
        check_move_sequence(left, right, result)
    for width in (2, 3, 4):
        left, right = quartet_blowup(width)
        result = certificate(left, right)
        assert result["lower_bound"] == 1 and result["upper_bound"] == width
        check_move_sequence(left, right, result)
    print(json.dumps({"tree_pairs_checked": pairs_checked, "greedy_family_checks": 80,
                      "exact_gadget_counts": [3, 4, 8], "bound_gap_widths": [2, 3, 4],
                      "separating_example": strict_gap}, indent=2))


if __name__ == "__main__":
    main()
