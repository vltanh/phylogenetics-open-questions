#!/usr/bin/env python3
"""All minimum leaf removals for ordinary binary gene/species trees.

No fixed forbidden-triple hypergraph is used. Every search state recomputes
ordinary LCA reconciliation, then branches on a fresh NAD witness. Leaf copies
have distinct IDs even when their species labels agree. Arithmetic is exact.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
import random
from typing import Iterator


def bits(mask: int) -> Iterator[int]:
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


@dataclass(frozen=True)
class SpeciesNode:
    children: tuple[int, int] | None
    mask: int


@dataclass(frozen=True)
class GeneNode:
    children: tuple[int, int] | None
    mask: int
    leaf: int | None
    support: Fraction


@dataclass
class Decision:
    count: int
    best_score: Fraction
    best_count: int
    deleted: int | None = None
    children: tuple[Decision, ...] = ()


class Instance:
    def __init__(self, data: dict):
        self.species: list[SpeciesNode] = []
        self.species_index: dict[str, int] = {}
        self.species_leaf_node: dict[str, int] = {}

        def parse_species(tree):
            if isinstance(tree, str):
                if tree in self.species_index:
                    raise ValueError("species labels must be unique")
                bit = len(self.species_index)
                self.species_index[tree] = bit
                index = len(self.species)
                self.species.append(SpeciesNode(None, 1 << bit))
                self.species_leaf_node[tree] = index
                return index
            if not isinstance(tree, list) or len(tree) != 2:
                raise ValueError("species tree must be binary lists with string leaves")
            left, right = map(parse_species, tree)
            index = len(self.species)
            self.species.append(SpeciesNode((left, right),
                self.species[left].mask | self.species[right].mask))
            return index

        self.species_root = parse_species(data["species"])
        self.parent = [-1] * len(self.species)
        self.depth = [0] * len(self.species)
        stack = [self.species_root]
        while stack:
            index = stack.pop()
            children = self.species[index].children
            if children:
                for child in children:
                    self.parent[child] = index
                    self.depth[child] = self.depth[index] + 1
                    stack.append(child)
        self.genes: list[GeneNode] = []
        self.names: list[str] = []
        self.labels: list[str] = []
        self.gene_roots: list[int] = []

        def parse_gene(tree):
            if isinstance(tree, str) or isinstance(tree, dict) and "leaf" in tree:
                label = tree if isinstance(tree, str) else tree["species"]
                leaf = len(self.names)
                name = f"{label}@{leaf}" if isinstance(tree, str) else str(tree["leaf"])
                if label not in self.species_index:
                    raise ValueError(f"unknown species {label}")
                if name in self.names:
                    raise ValueError(f"duplicate gene-copy ID {name}")
                self.names.append(name)
                self.labels.append(label)
                index = len(self.genes)
                self.genes.append(GeneNode(None, 1 << leaf, leaf, Fraction(0)))
                return index
            support = Fraction(0)
            if isinstance(tree, dict):
                support = Fraction(str(tree.get("support", 0)))
                tree = tree.get("children")
            if not isinstance(tree, list) or len(tree) != 2:
                raise ValueError("gene nodes must be binary; leaf IDs must be distinct")
            if not 0 <= support <= 1:
                raise ValueError("bootstrap support must lie in [0,1]")
            left, right = map(parse_gene, tree)
            index = len(self.genes)
            self.genes.append(GeneNode((left, right),
                self.genes[left].mask | self.genes[right].mask, None, support))
            return index

        forest = data.get("genes")
        if forest is None:
            forest = [data["gene"]]
        if not forest:
            raise ValueError("the forest must contain at least one gene tree")
        self.gene_roots = [parse_gene(tree) for tree in forest]
        self.universe = (1 << len(self.names)) - 1
        self.species_gene_masks = [0] * len(self.species)
        for index, node in enumerate(self.species):
            self.species_gene_masks[index] = sum(1 << leaf
                for leaf, label in enumerate(self.labels)
                if node.mask & (1 << self.species_index[label]))
        self.outside = [0] * len(self.genes)
        for root in self.gene_roots:
            tree_mask = self.genes[root].mask
            stack = [root]
            while stack:
                index = stack.pop()
                self.outside[index] = tree_mask & ~self.genes[index].mask
                if self.genes[index].children:
                    stack.extend(self.genes[index].children)

    def lca(self, left: int, right: int) -> int:
        while self.depth[left] > self.depth[right]:
            left = self.parent[left]
        while self.depth[right] > self.depth[left]:
            right = self.parent[right]
        while left != right:
            left, right = self.parent[left], self.parent[right]
        return left

    def witness(self, deleted: int) -> tuple[int, int, int] | None:
        """Return an ordinary LCA NAD witness, recomputed after deletions."""
        retained = self.universe & ~deleted
        supports = [0] * len(self.genes)
        mappings = [-1] * len(self.genes)
        for index, node in enumerate(self.genes):
            if node.leaf is not None:
                if retained & node.mask:
                    label = self.labels[node.leaf]
                    supports[index] = 1 << self.species_index[label]
                    mappings[index] = self.species_leaf_node[label]
                continue
            left, right = node.children
            supports[index] = supports[left] | supports[right]
            if mappings[left] < 0 or mappings[right] < 0:
                mappings[index] = max(mappings[left], mappings[right])
                continue
            mapped = self.lca(mappings[left], mappings[right])
            mappings[index] = mapped
            if supports[left] & supports[right]:
                continue  # apparent duplication
            if mapped != mappings[left] and mapped != mappings[right]:
                continue  # speciation
            spanning, other = (left, right) if mapped == mappings[left] else (right, left)
            sl, sr = self.species[mapped].children
            a = next(bits(self.genes[spanning].mask & retained & self.species_gene_masks[sl]))
            b = next(bits(self.genes[spanning].mask & retained & self.species_gene_masks[sr]))
            c = next(bits(self.genes[other].mask & retained))
            return a, b, c
        return None

    def certificate_feasible(self, deleted: int) -> bool:
        """Independent finite cluster-certificate interpretation of Lean Defs."""
        retained = self.universe & ~deleted
        for gene in self.genes:
            if not gene.children:
                continue
            left, right = gene.children
            for first, other in ((left, right), (right, left)):
                A = {self.labels[x] for x in bits(self.genes[first].mask & retained)}
                B = {self.labels[x] for x in bits(self.genes[other].mask & retained)}
                if not B or A & B:
                    continue
                amask = sum(1 << self.species_index[x] for x in A)
                union = amask | sum(1 << self.species_index[x] for x in B)
                for species in self.species:
                    if species.children:
                        sl, sr = species.children
                        if (union & ~species.mask == 0 and
                            amask & self.species[sl].mask and amask & self.species[sr].mask):
                            return False
        return True

    def bootstrap_score(self, deleted: int) -> Fraction:
        retained = self.universe & ~deleted
        score = Fraction(0)
        for index, node in enumerate(self.genes):
            if node.children and node.support:
                left, right = node.children
                if (self.genes[left].mask & retained and self.genes[right].mask & retained
                        and self.outside[index] & retained):
                    score += node.support
        return score

    def names_of(self, deleted: int) -> list[str]:
        return [self.names[x] for x in bits(deleted)]

    def _search(self, budget: int, deleted: int, protected: int) -> Decision | None:
        if deleted & protected:
            return None
        witness = self.witness(deleted)
        if witness is None:
            return Decision(1, self.bootstrap_score(deleted), 1, deleted)
        if budget == 0:
            return None
        a, b, c = (1 << x for x in witness)
        children = []
        for extra, keep in ((a, protected), (b, protected | a), (c, protected | a | b)):
            child = self._search(budget - 1, deleted | extra, keep)
            if child:
                children.append(child)
        if not children:
            return None
        best = max(child.best_score for child in children)
        return Decision(sum(child.count for child in children), best,
            sum(child.best_count for child in children if child.best_score == best),
            children=tuple(children))

    def solve(self, max_k: int | None = None) -> tuple[int, Decision]:
        cap = len(self.names) if max_k is None else min(max_k, len(self.names))
        for budget in range(cap + 1):
            result = self._search(budget, 0, 0)
            if result:
                return budget, result
        raise ValueError(f"no feasible removal of at most {cap} leaves")


def enumerate_solutions(result: Decision, best_only: bool = False) -> Iterator[int]:
    stack = [result]
    while stack:
        node = stack.pop()
        if node.deleted is not None:
            yield node.deleted
        else:
            stack.extend(reversed([child for child in node.children
                if not best_only or child.best_score == node.best_score]))


def sample_solution(result: Decision, rng: random.Random, best_only=False) -> int:
    node = result
    while node.deleted is None:
        children = [child for child in node.children
            if not best_only or child.best_score == node.best_score]
        target = rng.randrange(node.best_count if best_only else node.count)
        for child in children:
            count = child.best_count if best_only else child.count
            if target < count:
                node = child
                break
            target -= count
    return node.deleted


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input")
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--limit", type=int)
    parser.add_argument("--max-k", type=int)
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args()
    with open(args.input) as stream:
        instance = Instance(json.load(stream))
    k, result = instance.solve(args.max_k)
    marginals = [0] * len(instance.names)
    for deleted in enumerate_solutions(result):
        for leaf in bits(deleted):
            marginals[leaf] += 1
    report = {
        "minimum_removed": k,
        "optimal_count": result.count,
        "sharp_general_bound": 3 ** k,
        "bootstrap_best_score": str(result.best_score),
        "bootstrap_best_count": result.best_count,
        "one_bootstrap_best": instance.names_of(next(enumerate_solutions(result, True))),
        "uniform_sample": instance.names_of(sample_solution(result, random.Random(args.seed))),
        "deletion_marginals": {name: {"numerator": marginals[i], "denominator": result.count}
            for i, name in enumerate(instance.names)},
    }
    if args.all:
        solutions = enumerate_solutions(result)
        if args.limit is not None:
            from itertools import islice
            solutions = islice(solutions, args.limit)
        report["optimal_deletions"] = [instance.names_of(D) for D in solutions]
        report["enumeration_truncated"] = len(report["optimal_deletions"]) < result.count
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
