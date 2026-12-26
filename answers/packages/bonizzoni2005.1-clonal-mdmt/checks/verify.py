#!/usr/bin/env python3
"""Independent finite checks; these support, and do not replace, the proof.

Exhaustively optimize all weak node maps for every binary species topology
on small label sets, then compare to the theorem and validate the returned map.
The independent optimizer does not use the clonal recurrence.
"""
from functools import lru_cache
from pathlib import Path
import itertools
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "algorithm"))
from mdmt import canonical_species, gene_tree, solve, table


@lru_cache(None)
def topologies(labels):
    if len(labels) == 1:
        return (labels[0],)
    answer = []
    first, others = labels[0], labels[1:]
    for mask in range(1 << len(others)):
        left = (first,) + tuple(x for j, x in enumerate(others) if mask & (1 << j))
        right = tuple(x for j, x in enumerate(others) if not mask & (1 << j))
        if not right:
            continue
        for a in topologies(left):
            for b in topologies(right):
                answer.append((a, b))
    return tuple(answer)


def species_nodes(species):
    data = {}
    def visit(t, path):
        if isinstance(t, str):
            data[path] = frozenset([t])
        else:
            visit(t[0], path + "0")
            visit(t[1], path + "1")
            data[path] = data[path + "0"] | data[path + "1"]
    visit(species, "")
    return data


def fixed_species_cost(gene, species):
    """Forced-image DP over ALL descendant image pairs, weak leaves allowed."""
    nodes = species_nodes(species)
    paths = tuple(nodes)
    below = {p: tuple(q for q in paths if q.startswith(p)) for p in paths}
    inf = 10**15
    def visit(g):
        if isinstance(g, str):
            return {p: 0 if g in nodes[p] else inf for p in paths}
        w, left, right = g
        lt, rt = visit(left), visit(right)
        return {p: min(lt[q] + rt[r] + (w if p == q or p == r else 0)
                       for q in below[p] for r in below[p]) for p in paths}
    return min(visit(gene).values())


def check_map(answer):
    nodes = species_nodes(answer["species_tree"])
    mapping = answer["mapping"]
    def visit(g, path):
        image = mapping[path]
        assert image in nodes
        if isinstance(g, str):
            assert nodes[image] == frozenset([g])
            return 0
        w, left, right = g
        q, r = mapping[path + "0"], mapping[path + "1"]
        assert q.startswith(image) and r.startswith(image)
        return visit(left, path + "0") + visit(right, path + "1") + (
            w if image == q or image == r else 0)
    assert visit(answer["gene_tree"], "") == answer["optimum"]


@lru_cache(None)
def shapes(leaves):
    if leaves == 1:
        return (None,)
    results = set()
    for left_n in range(1, leaves):
        for left in shapes(left_n):
            for right in shapes(leaves - left_n):
                if repr(left) <= repr(right):
                    results.add((1, left, right))
    return tuple(sorted(results, key=repr))


def perfect(h):
    if not h:
        return None
    sub = perfect(h - 1)
    return 1, sub, sub


def lca_cost(gene, species):
    nodes = species_nodes(species)
    locate = {next(iter(v)): p for p, v in nodes.items() if len(v) == 1}
    def visit(g):
        if isinstance(g, str):
            return locate[g], 0
        w, left, right = g
        p, a = visit(left)
        q, b = visit(right)
        c = ""
        for x, y in zip(p, q):
            if x != y:
                break
            c += x
        return c, a + b + (w if c == p or c == q else 0)
    return visit(gene)[1]


def main():
    species_comparisons = cases = 0
    for p in range(4):
        species = topologies(tuple(["a"] + [f"b{i+1}" for i in range(p)]))
        for n in range(1, 8):
            for t in shapes(n):
                answer = solve(p, t)
                check_map(answer)
                costs = [fixed_species_cost(answer["gene_tree"], s) for s in species]
                assert min(costs) == answer["optimum"], (p, t, costs, answer)
                species_comparisons += len(species)
                assert min(lca_cost(answer["gene_tree"], s) for s in species) == n - 1
                cases += 1
    # Nonuniform and zero weights test the strengthened theorem.
    weighted_cases = 0
    for p in range(4):
        species = topologies(tuple(["a"] + [f"b{i+1}" for i in range(p)]))
        for w1, w2, w3 in itertools.product(range(3), repeat=3):
            t = (w1, (w2, None, None), (w3, None, None))
            answer = solve(p, t)
            check_map(answer)
            assert min(fixed_species_cost(answer["gene_tree"], s) for s in species) == answer["optimum"]
            species_comparisons += len(species)
            weighted_cases += 1
    perfect_cases = 0
    for h in range(9):
        t = perfect(h)
        for p in range(9):
            answer = solve(p, t)
            check_map(answer)
            assert answer["clonal_costs"] == [2**max(h-k, 0)-1 for k in range(p+1)]
            assert answer["optimum"] == min(p, h) + 2**max(h-p, 0) - 1
            assert lca_cost(answer["gene_tree"], answer["species_tree"]) == 2**h - 1
            perfect_cases += 1
    def height(t):
        return 0 if t is None else 1 + max(height(t[1]), height(t[2]))
    height_cases = 0
    for n in range(1, 10):
        for t in shapes(n):
            h = height(t)
            for p in range(h, h + 3):
                assert solve(p, t)["optimum"] == h
                height_cases += 1
    report = {"status": "passed", "unweighted_family_instances": cases,
              "weighted_family_instances": weighted_cases,
              "independent_species_tree_optimizations": species_comparisons,
              "perfect_two_parameter_checks": perfect_cases,
              "arbitrary_shape_height_checks": height_cases,
              "verification_boundary": "Finite checks for the prototype and the stated small instances."}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
