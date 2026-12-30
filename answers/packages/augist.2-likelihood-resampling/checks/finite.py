"""Exact finite-panel AUGIST likelihood resampling and rooted NEXUS export."""
import argparse
from collections import Counter
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction as F
from functools import cache
from math import comb, lcm
from pathlib import Path
import json
from random import Random


@dataclass(frozen=True)
class Branch:
    x: F
    tip: str | None = None
    children: tuple = ()


def parse_species(data):
    if isinstance(data, str):
        return Branch(F(1), data)
    x = F(data.get("x", 1))
    if not 0 <= x <= 1:
        raise ValueError("species-edge retention x must be in [0,1]")
    if "tip" in data and "children" not in data:
        return Branch(x, data["tip"])
    if "tip" in data or len(data.get("children", ())) != 2:
        raise ValueError("expected a species tip or a binary internal vertex")
    return Branch(x, children=tuple(map(parse_species, data["children"])))


def parse_gene(data):
    if isinstance(data, str) and data:
        return data
    if not isinstance(data, list) or len(data) != 2:
        raise ValueError("expected a rooted binary gene topology")
    return tuple(map(parse_gene, data))


def species_tips(branch):
    return (branch.tip,) if branch.tip is not None else sum(
        (species_tips(child) for child in branch.children), ()
    )


def gene_tips(tree):
    return (tree,) if isinstance(tree, str) else gene_tips(tree[0]) + gene_tips(tree[1])


@cache
def count_polynomial(i, j):
    """Sparse coefficients of the pure-death count mass in x = exp(-time)."""
    if i == j:
        return ((comb(i, 2), F(1)),)
    if j == 0 or i < j:
        return ()
    rate = comb(i, 2)
    result = Counter()
    for power, coefficient in count_polynomial(i - 1, j):
        term = coefficient * F(rate, rate - power)
        result[power] += term
        result[rate] -= term
    return tuple(result.items())


@cache
def count_mass(i, j, x):
    return sum((coefficient * x**power for power, coefficient in count_polynomial(i, j)), F(0))


def topology_probability(species, gene, allele_to_species):
    """Evaluate the MSC unranked topology mass with exact rational retentions."""
    species_names = species_tips(species)
    alleles = gene_tips(gene)
    if len(set(species_names)) != len(species_names) or len(set(alleles)) != len(alleles):
        raise ValueError("repeated species or allele label")
    positions = {name: set() for name in species_names}
    pairs = []

    def register(node):
        if isinstance(node, str):
            population = allele_to_species.get(node)
            if population not in positions:
                raise ValueError(f"gene label {node} has no species on the candidate")
            positions[population].add(node)
            return
        register(node[0])
        register(node[1])
        pairs.append((frozenset(node), node))

    register(gene)

    @cache
    def histories(start):
        layers = {start: F(1)}
        answer = {}
        for k in range(len(start), -1, -1):
            answer.update(layers)
            if k < 2 or not layers:
                break
            next_layer = Counter()
            for current, weight in layers.items():
                step = weight / comb(k, 2)
                for pair, parent in pairs:
                    if pair <= current:
                        next_layer[(current - pair) | {parent}] += step
            layers = next_layer
        return answer

    def entering(branch):
        if branch.tip is not None:
            return {frozenset(positions[branch.tip]): F(1)}
        left, right = map(leaving, branch.children)
        result = Counter()
        for a, weight_a in left.items():
            for b, weight_b in right.items():
                result[a | b] += weight_a * weight_b
        return result

    def leaving(branch):
        initial = entering(branch)
        if branch.x == 1:
            return initial
        result = Counter()
        for state, mass in initial.items():
            for after, conditional in histories(state).items():
                value = mass * conditional * count_mass(len(state), len(after), branch.x)
                if value:
                    result[after] += value
        return result

    final = frozenset((gene,))
    return sum((mass * histories(state).get(final, 0) for state, mass in entering(species).items()), F(0))


def weighted(table):
    values = [(key, F(weight)) for key, weight in table]
    if any(weight < 0 for _, weight in values):
        raise ValueError("locus weights must be nonnegative")
    total = sum(weight for _, weight in values)
    if total <= 0:
        raise ValueError("each locus needs positive total weight")
    return [(key, weight / total) for key, weight in values if weight]


def normalized(scores):
    maximal = max(scores)
    return tuple(score / maximal for score in scores) if maximal else tuple(scores)


def score_distribution(locus_tables):
    """Combine conditional independent loci, merging projectively equal score vectors."""
    distribution = None
    width = None
    for loci in locus_tables:
        compact = Counter()
        for scores, mass in weighted(loci):
            if not scores or min(scores) < 0:
                raise ValueError("every row needs a nonnegative likelihood for each candidate")
            if width is None:
                width = len(scores)
                distribution = {(F(1),) * width: F(1)}
            if width != len(scores):
                raise ValueError("all likelihood rows must have the same dimension")
            compact[normalized(scores)] += mass
        updated = Counter()
        for a, pa in distribution.items():
            for b, pb in compact.items():
                updated[normalized(tuple(x * y for x, y in zip(a, b, strict=True)))] += pa * pb
        distribution = updated
    if distribution is None:
        raise ValueError("at least one locus is required")
    return distribution


def topology_frequencies(distribution, topology_ids):
    """Uniform tie weight over distinct maximizing topologies, after length profiling."""
    result = Counter()
    for row, mass in distribution.items():
        peak = max(row)
        if peak == 0:
            result[None] += mass
            continue
        winners = {name for name, value in zip(topology_ids, row, strict=True) if value == peak}
        for name in winners:
            result[name] += mass / len(winners)
    return result


def clades(tree):
    """Nontrivial proper clades of a supplied rooted candidate."""
    if tree.tip is not None:
        return set()
    left, right = tree.children
    return clades(left) | clades(right) | {
        tuple(sorted(species_tips(child))) for child in tree.children if child.tip is None
    }


def load_data(filepath):
    raw = json.loads(filepath.read_text(), parse_float=Decimal)
    association = raw["association"]
    loci = [[(parse_gene(item["gene"]), F(item["weight"])) for item in locus]
            for locus in raw["loci"]]
    if not loci:
        raise ValueError("at least one locus is required")
    distributions = [weighted(locus) for locus in loci]
    species = [(item["id"], parse_species(item["tree"])) for item in raw["panel"]]
    if not species:
        raise ValueError("the candidate panel is empty")
    labels = set(species_tips(species[0][1]))
    topology_clades = {}
    names_by_clades = {}
    for name, tree in species:
        tips = species_tips(tree)
        if len(set(tips)) != len(tips) or set(tips) != labels:
            raise ValueError("all full candidates need the same distinct species labels")
        shape = frozenset(clades(tree))
        if topology_clades.setdefault(name, shape) != shape or names_by_clades.setdefault(shape, name) != name:
            raise ValueError("all parameterizations of a topology must share one unique panel ID")
    for distribution in distributions:
        for gene, _ in distribution:
            tips = gene_tips(gene)
            if len(set(tips)) != len(tips) or any(association.get(a) not in labels for a in tips):
                raise ValueError("every observed allele needs one mapped species and a unique gene-tree label")
    return species, association, distributions, topology_clades


def draw(distribution, rng):
    scale = lcm(*(p.denominator for _, p in distribution))
    ticket = rng.randrange(scale)
    for gene, probability in distribution:
        ticket -= int(probability * scale)
        if ticket < 0:
            return gene
    raise AssertionError("locus probabilities did not sum to one")


def quote(label):
    return "'" + label.replace("'", "''") + "'"


def newick(gene):
    if isinstance(gene, str):
        return quote(gene)
    return "(" + ",".join(map(newick, gene)) + ")"


def export_blocks(species_names, association, loci, repetitions, seed):
    """One rooted genealogy per locus per stored block, without redrawing within a search."""
    if repetitions < 1:
        raise ValueError("at least one replicate is required")
    alleles = sorted({a for table in loci for gene, _ in table for a in gene_tips(gene)})
    lines = ["#NEXUS"]
    for title, names in (("SpeciesTaxa", species_names), ("GeneTaxa", alleles)):
        lines.extend(("BEGIN TAXA;", f" TITLE {title};", f" DIMENSIONS NTAX={len(names)};",
                      " TAXLABELS " + " ".join(map(quote, names)) + ";", "END;"))
    lines.extend(("BEGIN TAXAASSOCIATION;", " TITLE Genes_in_species;",
                  " TAXA SpeciesTaxa, GeneTaxa;"))
    by_species = {}
    for allele in alleles:
        by_species.setdefault(association[allele], []).append(allele)
    mappings = [quote(s) + " / " + " ".join(map(quote, group)) for s, group in sorted(by_species.items())]
    lines.extend((" ASSOCIATES " + ", ".join(mappings) + ";", "END;"))
    rng = Random(seed)
    for r in range(repetitions):
        lines.extend(("BEGIN TREES;", f" TITLE Replicate_{r + 1};", " LINK TAXA=GeneTaxa;"))
        for locus, table in enumerate(loci, 1):
            lines.append(f" TREE Locus_{locus} = [&R] " + newick(draw(table, rng)) + ";")
        lines.append("END;")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--export", type=Path, help="write rooted gene replicate blocks in NEXUS")
    parser.add_argument("--repetitions", type=int, default=100)
    parser.add_argument("--seed", type=int, default=1)
    args = parser.parse_args()
    panel, association, loci, topology_clades = load_data(args.input)
    if args.export:
        names = sorted(species_tips(panel[0][1]))
        args.export.write_text(export_blocks(names, association, loci, args.repetitions, args.seed))
        return

    @cache
    def vector(gene):
        return tuple(topology_probability(species, gene, association) for _, species in panel)

    distribution = score_distribution([[(vector(gene), weight) for gene, weight in locus] for locus in loci])
    frequencies = topology_frequencies(distribution, [name for name, _ in panel])
    support = Counter()
    for name, mass in frequencies.items():
        if name is not None:
            for clade in topology_clades[name]:
                support[clade] += mass
    print(json.dumps({
        "topologies": {name: str(frequencies[name]) for name in sorted(n for n in frequencies if n is not None)},
        "zero_likelihood": str(frequencies[None]),
        "clades": [{"labels": names, "frequency": str(f)} for names, f in sorted(support.items())],
        "score_vectors": len(distribution),
    }, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
