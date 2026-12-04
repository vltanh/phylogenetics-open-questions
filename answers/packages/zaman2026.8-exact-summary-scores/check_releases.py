#!/usr/bin/env python3
"""Reproduce the author releases' scores on synthetic trees."""

import argparse
from itertools import combinations
from math import comb
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def clades(tree):
    if isinstance(tree, str):
        leaves = {tree}
        return leaves, [leaves]
    children = [clades(child) for child in tree]
    leaves = set().union(*(group for group, _ in children))
    return leaves, [leaves, *(c for _, family in children for c in family)]


def newick(tree):
    if isinstance(tree, str):
        return tree
    return "(" + ",".join(map(newick, tree)) + ")"


def resolved(family, label_set, arity):
    for clade in family:
        overlap = clade & label_set
        if len(overlap) == 2:
            if arity == 3:
                return frozenset(overlap)
            return frozenset((frozenset(overlap), frozenset(label_set - overlap)))
    return None


def direct_score(species, genes, arity):
    species_tips, species_clades = clades(species)
    result = 0
    for gene in genes:
        tips, gene_clades = clades(gene)
        for labels in combinations(tips & species_tips, arity):
            subset = set(labels)
            gene_shape = resolved(gene_clades, subset, arity)
            if gene_shape is not None and gene_shape == resolved(species_clades, subset, arity):
                result += 1
    return result


def balanced(labels):
    if len(labels) == 1:
        return labels[0]
    middle = len(labels) // 2
    return balanced(labels[:middle]), balanced(labels[middle:])


def verify(executable, tool, arity, work, species, genes, expected, wide=False):
    expected_name = "TRIPLET_SCORE" if arity == 3 else "QUARTET_SCORE"
    species_path = work / "species.tre"
    genes_path = work / "genes.tre"
    output_path = work / "score.txt"
    species_path.write_text(newick(species) + ";\n")
    genes_path.write_text("".join(newick(gene) + ";\n" for gene in genes))
    env = dict(os.environ)
    env.pop(tool.upper() + "_WEIGHT_FORCE_DOUBLE", None)
    env.pop(tool.upper() + "_WEIGHT_FORCE_LONG", None)
    if wide:
        # This legacy name selects the configured wide arithmetic, here Int128.
        env[tool.upper() + "_WEIGHT_FORCE_DOUBLE"] = "1"
    run = subprocess.run(
        [str(executable), "--cpu", "-t", "2", "-i", str(genes_path),
         "-c", str(species_path), "--large-n-score-type", "int128",
         "-o", str(output_path)],
        check=True, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        env=env,
    )
    if wide:
        assert "Weight accumulation: INT128" in run.stdout
    assert output_path.read_text().strip() == f"{expected_name}: {expected}"
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("astralx", type=Path)
    parser.add_argument("stelarx", type=Path)
    parser.add_argument("scratch", type=Path)
    args = parser.parse_args()
    args.scratch.mkdir(parents=True, exist_ok=True)
    species = ((("a", "b"), "c"), (("d", "e"), "f"))
    unresolved = (("a", "b", "c"), (("d", "e"), "f"))
    genes = [species, ((("a", "b", "c"), "f"), ("d", "e")), ((("a", "b"), "c"), ("d", "e"))]
    large = balanced([f"t{i:03d}" for i in range(500)])
    with TemporaryDirectory(dir=args.scratch) as tmp:
        work = Path(tmp).resolve()
        for tool, executable, arity in (("astralx", args.astralx, 4), ("stelarx", args.stelarx, 3)):
            chosen = executable.resolve()
            small = verify(chosen, tool, arity, work, species, genes, direct_score(species, genes, arity))
            poly = verify(chosen, tool, arity, work, unresolved, genes,
                          direct_score(unresolved, genes, arity))
            expected = 1000 * comb(500, arity)
            verify(chosen, tool, arity, work, large, [large] * 1000, expected)
            verify(chosen, tool, arity, work, large, [large] * 1000, expected, wide=True)
            print(f"PASS {tool}: sparse/unresolved gene trees {small}, unresolved species tree {poly}, "
                  f"500 taxa x 1000 loci {expected} with default and INT128 paths")


if __name__ == "__main__":
    main()
