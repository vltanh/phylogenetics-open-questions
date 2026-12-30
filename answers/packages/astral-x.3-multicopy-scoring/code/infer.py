"""Extend ASTRAL-X local inference to rooted multicopy families."""

import argparse
import json
from pathlib import Path

from guides import (
    encode,
    solve,
    solve_local,
    solve_native,
    solve_transitions,
    transition_table,
    universe,
)
from tagged import PackedGene, parse, plain_name


def optimize(genes, candidates, seed_complete=False):
    """All valid decompositions in a supplied species cluster family."""
    taxa = universe(genes)
    ids = {name: i for i, name in enumerate(taxa)}
    full = (1 << len(taxa)) - 1
    clusters = {encode(cluster, ids) for cluster in candidates}
    if seed_complete:
        for gene in genes:
            if len(gene.species) != len(taxa) or len(gene.children) != 2 * len(taxa) - 1:
                continue
            if "D" in gene.tags:
                continue
            masks = [0] * len(gene.children)
            for u in range(len(masks) - 1, -1, -1):
                if gene.children[u]:
                    left, right = gene.children[u]
                    masks[u] = masks[left] | masks[right]
                else:
                    masks[u] = 1 << ids[gene.labels[u]]
            clusters.update(masks)
    clusters.discard(0)
    clusters.add(full)
    clusters.update(1 << i for i in range(len(taxa)))
    graph = {
        (a, p ^ a)
        for p in clusters
        for a in clusters
        if p & a == a and a < (p ^ a) and (p ^ a) in clusters
    }
    return solve(taxa, transition_table(genes, taxa, graph))


def read_genes(source, mapping=None, infer_tags=False):
    lookup = {}
    if mapping:
        for line in mapping.read_text().splitlines():
            if not line:
                continue
            key, name = line.split("\t")
            if key in lookup:
                raise ValueError("Duplicate gene label in the mapping")
            lookup[plain_name(key)] = plain_name(name)
    result = []
    for tree in source.read_text().split(";"):
        if tree.strip():
            raw = parse(tree, lookup, tagged=not infer_tags)
            result.append(PackedGene(*raw, infer_tags=infer_tags))
    if not result:
        raise ValueError("Provide at least one rooted family")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gene_trees", type=Path, help="rooted binary Newick gene trees")
    parser.add_argument("--mapping", type=Path, help="tab-separated gene and species names")
    parser.add_argument(
        "--infer-tags",
        action="store_true",
        help="ignore internal labels and assign D exactly at overlaps",
    )
    parser.add_argument("--clusters", type=Path, help="JSON array of species clusters")
    parser.add_argument(
        "--seed-complete",
        action="store_true",
        help="add clusters from complete single-copy speciation families",
    )
    parser.add_argument(
        "--transitions", type=Path, help="JSON pairs of disjoint species clusters"
    )
    parser.add_argument("--native-classpath", help="classpath for MulticopyBridge and ASTRAL-X")
    parser.add_argument("--scratch", type=Path, help="working directory for native exchange")
    args = parser.parse_args()
    cluster_mode = args.clusters is not None or args.seed_complete
    if sum([cluster_mode, bool(args.native_classpath), bool(args.transitions)]) > 1:
        parser.error("Choose cluster mode, explicit transitions or the native local search")
    if args.native_classpath and (args.scratch is None or not args.scratch.is_dir()):
        parser.error("--native-classpath needs an existing --scratch directory")
    try:
        genes = read_genes(args.gene_trees, args.mapping, args.infer_tags)
        if args.native_classpath:
            score, tree = solve_native(genes, args.native_classpath, args.scratch)
        elif args.transitions:
            score, tree = solve_transitions(genes, json.loads(args.transitions.read_text()))
        elif cluster_mode:
            candidates = json.loads(args.clusters.read_text()) if args.clusters else []
            score, tree = optimize(genes, candidates, args.seed_complete)
        else:
            score, tree = solve_local(genes)
    except (OSError, TypeError, ValueError, KeyError) as error:
        parser.error(str(error))
    print(json.dumps({"equivalence_quartet_score": score, "species_tree": tree}, indent=2))


if __name__ == "__main__":
    main()
