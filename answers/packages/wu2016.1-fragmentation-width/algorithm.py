#!/usr/bin/env python3
"""Exact MSC gene-tree probabilities by component lineage counts.

Standard-library reference implementation. A population branch is specified by
x=exp(-t), supplied as a rational number; the returned probability is exact.
The root population has infinite duration. This is not a floating-point
implementation or a production performance claim.

CLI: python algorithm.py example.json
JSON gene_tree: a label or [left,right].
JSON species_tree: {"name": "A", "survival": "1/2"} or
                  {"children": [left,right], "survival": "1/2"}.
JSON gene_species maps gene labels to species labels (optional for one sample).
A survival omitted from a non-root node defaults to 1/2; root survival is ignored.
"""
from __future__ import annotations

import argparse
import json
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, factorial
from pathlib import Path
from typing import Union

GeneTree = Union[str, tuple["GeneTree", "GeneTree"]]
Q = Fraction


def parse_gene(value) -> GeneTree:
    if isinstance(value, str):
        return value
    if not isinstance(value, list) or len(value) != 2:
        raise ValueError("A gene-tree node must be a string or a two-element list")
    return parse_gene(value[0]), parse_gene(value[1])


@lru_cache(maxsize=None)
def leaf_word(tree: GeneTree) -> tuple[str, ...]:
    if isinstance(tree, str):
        return (tree,)
    return leaf_word(tree[0]) + leaf_word(tree[1])


@lru_cache(maxsize=None)
def leaves(tree: GeneTree) -> frozenset[str]:
    return frozenset(leaf_word(tree))


def nodes(tree: GeneTree) -> list[GeneTree]:
    if isinstance(tree, str):
        return [tree]
    return [tree] + nodes(tree[0]) + nodes(tree[1])


def components(gene: GeneTree, present: frozenset[str]) -> list[GeneTree]:
    """Unique maximal gene clades contained in the present gene set."""
    if leaves(gene) <= present:
        return [gene]
    if isinstance(gene, str):
        return []
    return components(gene[0], present) + components(gene[1], present)


@lru_cache(maxsize=None)
def histories(tree: GeneTree) -> int:
    """Number of compatible complete orders of internal coalescences."""
    if isinstance(tree, str):
        return 1
    left, right = tree
    return (comb(len(leaves(tree)) - 2, len(leaves(left)) - 1)
            * histories(left) * histories(right))


@lru_cache(maxsize=None)
def rate(n: int) -> int:
    return n * (n - 1) // 2


def product_q(values) -> Q:
    answer = Q(1)
    for value in values:
        answer *= value
    return answer


@lru_cache(maxsize=None)
def history_weight(enter: int, leave: int, survival: Q) -> Q:
    """Weight of ONE particular ordered pair-merger history on a branch.

    The divided-difference formula is exact for rational survival. It keeps the
    full Kingman diagonal rate choose(k,2); incompatible mergers are killed.
    """
    if not 1 <= leave <= enter:
        return Q(0)
    if enter == leave:
        return survival ** rate(enter)
    return ((history_weight(enter - 1, leave, survival)
             - history_weight(enter, leave + 1, survival))
            / (rate(enter) - rate(leave)))


def branch_transfer(table: dict[tuple[int, ...], Q], survival: Q):
    result = defaultdict(Q)
    # This order fills O(n^2) divided differences without a deep recursive call.
    limit = max((sum(r) for r in table), default=0)
    for enter in range(1, limit + 1):
        for leave in range(enter, 0, -1):
            history_weight(enter, leave, survival)
    for entering, mass in table.items():
        for leaving in product(*(range(1, x + 1) for x in entering)):
            differences = [a - b for a, b in zip(entering, leaving)]
            shuffles = factorial(sum(differences))
            for count in differences:
                shuffles //= factorial(count)
            result[leaving] += (mass * shuffles * history_weight(
                sum(entering), sum(leaving), survival))
    return {key: value for key, value in result.items() if value}


def graft_factor(target: GeneTree, old_counts: dict[GeneTree, int]):
    """Count and history multiplier for a coarse gene-tree skeleton.

    Every old component is used exactly once, at its original gene-tree position.
    This computes the same product as the adjacent-glue plan formalized in Lean.
    """
    if target in old_counts:
        return old_counts[target], 1
    if isinstance(target, str):
        raise ValueError("Invalid component assembly: a leaf is missing")
    left, lh = graft_factor(target[0], old_counts)
    right, rh = graft_factor(target[1], old_counts)
    return left + right, comb(left + right - 2, left - 1) * lh * rh


def assembly_plan(old: list[GeneTree], target: list[GeneTree], gene: GeneTree):
    """Witness compilation into the adjacent swaps/glues of the Lean model.

    The evaluator uses graft_factor to avoid repeatedly executing these swaps.
    """
    order = {label: i for i, label in enumerate(leaf_word(gene))}
    current = list(old)
    ops: list[tuple[str, int]] = []
    desired = sorted(current, key=lambda t: min(order[x] for x in leaves(t)))
    for position, tree in enumerate(desired):
        j = current.index(tree)
        while j > position:
            current[j - 1], current[j] = current[j], current[j - 1]
            ops.append(("swap", j - 1))
            j -= 1

    def join(tree):
        if tree in current:
            return
        if isinstance(tree, str):
            raise ValueError("Missing leaf in assembly plan")
        join(tree[0])
        join(tree[1])
        i = current.index(tree[0])
        assert current[i + 1] == tree[1]
        current[i:i + 2] = [tree]
        ops.append(("glue", i))

    for tree in target:
        join(tree)
    assert current == target
    return ops


def apply_count_plan(ops, entering):
    state = list(entering)
    factor = 1
    for kind, index in ops:
        if kind == "swap":
            state[index], state[index + 1] = state[index + 1], state[index]
        elif kind == "glue":
            left, right = state[index:index + 2]
            factor *= comb(left + right - 2, left - 1)
            state[index:index + 2] = [left + right]
        else:
            raise ValueError("Unknown assembly operation")
    return tuple(state), factor


@dataclass(frozen=True)
class Population:
    name: str | None = None
    children: tuple["Population", "Population"] | None = None
    survival: Q = Q(1, 2)

    @staticmethod
    def parse(value):
        survival = Q(value.get("survival", "1/2"))
        if not 0 <= survival <= 1:
            raise ValueError("Branch survival must lie in [0,1]")
        if "name" in value:
            if "children" in value:
                raise ValueError("A population cannot have both name and children")
            return Population(name=str(value["name"]), survival=survival)
        children = value.get("children")
        if not isinstance(children, list) or len(children) != 2:
            raise ValueError("An ancestral population must have two children")
        return Population(children=tuple(Population.parse(c) for c in children),
                          survival=survival)

    def taxa(self):
        if self.name is not None:
            return (self.name,)
        return self.children[0].taxa() + self.children[1].taxa()


def from_topology(tree: GeneTree, survival=Q(1, 2)) -> Population:
    if isinstance(tree, str):
        return Population(name=tree, survival=survival)
    return Population(children=(from_topology(tree[0], survival),
                                from_topology(tree[1], survival)), survival=survival)


def probability(gene: GeneTree, species: Population, gene_species=None):
    mapping = gene_species or {label: label for label in leaves(gene)}
    gene_labels = leaf_word(gene)
    species_labels = species.taxa()
    if len(set(gene_labels)) != len(gene_labels):
        raise ValueError("Gene labels must be distinct")
    if len(set(species_labels)) != len(species_labels):
        raise ValueError("Sampled species labels must be distinct")
    if set(mapping) != set(gene_labels) or set(mapping.values()) != set(species_labels):
        raise ValueError("Map every gene exactly once and sample every species")
    stats = {"populations": 0, "genes": len(gene_labels), "fragment_width": 0,
             "active_width": 0, "max_state_volume": 1, "max_visited_states": 1}

    def recurse(pop: Population, root=False):
        present = frozenset(g for g, s in mapping.items() if s in pop.taxa())
        comp = components(gene, present)
        capacities = [len(leaves(c)) for c in comp]
        stats["populations"] += 1
        stats["fragment_width"] = max(stats["fragment_width"], len(comp))
        stats["active_width"] = max(stats["active_width"], sum(c > 1 for c in capacities))
        stats["max_state_volume"] = max(stats["max_state_volume"],
                                         int(product_q(capacities)))
        if pop.children is None:
            table = {tuple(capacities): product_q(histories(c) for c in comp)}
        else:
            left_comp, left = recurse(pop.children[0])
            right_comp, right = recurse(pop.children[1])
            table = defaultdict(Q)
            for a, p in left.items():
                for b, q in right.items():
                    old = dict(zip(left_comp + right_comp, a + b))
                    result = [graft_factor(c, old) for c in comp]
                    table[tuple(r[0] for r in result)] += p*q*product_q(r[1] for r in result)
        stats["max_visited_states"] = max(stats["max_visited_states"], len(table))
        if root:
            assert len(comp) == 1
            return sum((mass / product_q(rate(j) for j in range(2, r[0] + 1))
                        for r, mass in table.items()), Q(0))
        output = branch_transfer(table, pop.survival)
        stats["max_visited_states"] = max(stats["max_visited_states"], len(output))
        return comp, output

    return recurse(species, root=True), stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    gene = parse_gene(data["gene_tree"])
    species = Population.parse(data["species_tree"])
    answer, stats = probability(gene, species, data.get("gene_species"))
    print(json.dumps({"probability": str(answer), "decimal": float(answer),
                      "exact": True, "statistics": stats}, indent=2))


if __name__ == "__main__":
    main()
