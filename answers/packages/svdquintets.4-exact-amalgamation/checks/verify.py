#!/usr/bin/env python3
"""Independent graph pruning and exhaustive finite-tree checks."""
from collections import deque
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from quintet_dp import (matches_center, oriented_clusters, read_problem, solve,
                       tree_adjacency, tree_from_splits)


def binary_trees(taxa):
    trees = [[("I0", t) for t in taxa[:3]]]
    for j, tip in enumerate(taxa[3:], 1):
        out = []
        for edges in trees:
            for i, (a, b) in enumerate(edges):
                v = f"I{j}"
                out.append(edges[:i] + edges[i+1:] + [(a, v), (v, b), (v, tip)])
        trees = out
    return trees


def prune_quintet(taxa, edges, selected):
    """Physically remove absent tips and suppress degree-two vertices."""
    adj = tree_adjacency(taxa, edges)
    selected = set(selected)
    todo = deque(v for v in adj if len(adj[v]) == 1 and v not in selected)
    while todo:
        v = todo.popleft()
        if v not in adj or len(adj[v]) != 1 or v in selected:
            continue
        u = next(iter(adj.pop(v)))
        adj[u].remove(v)
        if len(adj[u]) == 1 and u not in selected:
            todo.append(u)
    for v in list(adj):
        if v in adj and len(adj[v]) == 2:
            a, b = adj.pop(v)
            adj[a].remove(v); adj[b].remove(v)
            adj[a].add(b); adj[b].add(a)
    cherries = sorted(tuple(sorted(t for t in ns if t in selected))
                      for v, ns in adj.items() if v not in selected
                      and sum(t in selected for t in ns) == 2)
    assert len(cherries) == 2
    middle, = selected - set(cherries[0]) - set(cherries[1])
    return cherries[0], middle, cherries[1]


def all_quintets(selected):
    for middle in selected:
        rest = sorted(set(selected) - {middle})
        for partner in rest[1:]:
            left = (rest[0], partner)
            right = tuple(x for x in rest if x not in left)
            yield left, middle, right


def tripartitions(taxa, edges):
    adj = tree_adjacency(taxa, edges)
    bit = {t: 1 << i for i, t in enumerate(taxa)}
    result = []
    for v, ns in adj.items():
        if v in bit:
            continue
        parts = []
        for u in ns:
            todo, seen, mask = [u], {v}, 0
            while todo:
                x = todo.pop()
                if x in seen:
                    continue
                seen.add(x); mask |= bit.get(x, 0)
                todo.extend(adj[x] - seen)
            parts.append(mask)
        result.append(parts)
    return result


def main():
    rng = Random(20261129)
    count = trees_checked = dp_checks = 0
    profiles = {}
    for n in range(5, 8):
        taxa = list("ABCDEFG"[:n]); bit = {t: 1 << i for i, t in enumerate(taxa)}
        trees = binary_trees(taxa)
        rows = list(combinations(taxa, 5))
        tree_profiles = []
        for edges in trees:
            parts = tripartitions(taxa, edges)
            profile = {}
            for selected in rows:
                actual = prune_quintet(taxa, edges, selected)
                profile[selected] = actual
                for q in all_quintets(selected):
                    masks = (sum(bit[t] for t in q[0]), bit[q[1]], sum(bit[t] for t in q[2]))
                    assert sum(matches_center(masks, p) for p in parts) == int(q == actual)
                    count += 1
            tree_profiles.append(profile)
            trees_checked += 1
        profiles[n] = (trees, tree_profiles)
        # Dense, conflicting, rationally weighted data; independent oracle prunes
        # every candidate and compares intact quintets, without using centers.
        for trial in range(3):
            weights = {q: F(rng.randrange(8), rng.randrange(1, 6))
                       for selected in rows for q in all_quintets(selected)}
            records = [{"left": list(q[0]), "middle": q[1], "right": list(q[2]), "weight": str(w)}
                       for q, w in weights.items()]
            scores = [sum((weights[q] for q in profile.values()), F(0)) for profile in tree_profiles]
            data = {"taxa": taxa, "quintets": records}
            report = solve(data)
            assert report["feasible"] and F(report["score"]) == max(scores)
            actual = sum((weights[prune_quintet(taxa, report["edges"], s)] for s in rows), F(0))
            assert actual == F(report["score"])
            dp_checks += 1
            # Union-of-guide-splits admits recombinations, not just guide trees.
            guides = [trees[i] for i in rng.sample(range(len(trees)), min(3, len(trees)))]
            data["guide_trees"] = [{"edges": e} for e in guides]
            allowed = read_problem(data)[5]
            admissible = [score for e, score in zip(trees, scores)
                          if oriented_clusters(taxa, e, taxa[0]) <= allowed]
            report = solve(data)
            assert F(report["score"]) == max(admissible)
            dp_checks += 1
        # Every anchor defines the same unrestricted unrooted search space.
        del data["guide_trees"]
        optimum = solve(data)["score"]
        for anchor in taxa[1:]:
            assert solve(dict(data, anchor=anchor))["score"] == optimum
    zero = {"taxa": list("ABCDE"), "quintets": []}
    assert solve(zero)["feasible"] and solve(zero)["score"] == "0"
    impossible = dict(zero, allowed_clusters=[])
    assert not solve(impossible)["feasible"]
    # A constrained tree may be large even though unrestricted search is not.
    # Iterative reconstruction must not fail on a long caterpillar.
    large_taxa = [f"t{i}" for i in range(1100)]
    top = ((1 << len(large_taxa)) - 1) ^ 1
    choices, a = {}, top
    while a.bit_count() > 1:
        b = a & -a
        choices[a] = (b, a ^ b)
        a ^= b
    large_edges = tree_from_splits(large_taxa, large_taxa[0], top, choices)
    tree_adjacency(large_taxa, large_edges)
    example = json.loads((ROOT / "examples/input.json").read_text())
    result = solve(example)
    assert result["feasible"]
    print(json.dumps({"binary_trees": trees_checked, "center_identity_checks": count,
                      "exact_dp_comparisons": dp_checks,
                      "anchor_invariance": True, "infeasible_zero_distinguished": True,
                      "iterative_reconstruction_taxa": len(large_taxa)}, indent=2))


if __name__ == "__main__":
    main()
