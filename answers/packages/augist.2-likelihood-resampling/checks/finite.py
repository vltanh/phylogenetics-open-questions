"""Exact finite-panel AUGIST likelihood resampling and rooted NEXUS export."""
import argparse
from collections import Counter
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction as F
from functools import cache
from math import comb, lcm, prod, log, log1p, isfinite
from pathlib import Path
import json
import re
from random import Random


@dataclass(frozen=True)
class Branch:
    x: F
    tip: str | None = None
    children: tuple = ()


def label(value):
    if not isinstance(value, str) or not value.strip() or value.strip() != value or not value.isprintable():
        raise ValueError("each label must be nonempty with no outer whitespace or control characters")
    return value


def rational(x):
    if isinstance(x, (bool, float)):
        raise ValueError("use an integer, decimal literal or rational string")
    return F(x)


def parse_species(data):
    if isinstance(data, str):
        return Branch(F(1), label(data))
    if not isinstance(data, dict) or set(data) - {"x", "tip", "children"}:
        raise ValueError("invalid species vertex")
    x = rational(data.get("x", 1))
    if not 0 <= x <= 1:
        raise ValueError("species-edge retention x must be in [0,1]")
    if "tip" in data and "children" not in data:
        return Branch(x, label(data["tip"]))
    if "tip" in data or not isinstance(data.get("children"), list) or len(data["children"]) != 2:
        raise ValueError("expected a species tip or a binary internal vertex")
    return Branch(x, children=tuple(map(parse_species, data["children"])))


def parse_gene(data):
    if isinstance(data, str) and data:
        return label(data)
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
    if not (isinstance(i, int) and isinstance(j, int)) or min(i, j) < 0:
        raise ValueError("lineage counts must be nonnegative integers")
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
    x = rational(x)
    if not 0 <= x <= 1:
        raise ValueError("retention outside [0,1]")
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
    values = [(key, rational(weight)) for key, weight in table]
    if any(weight < 0 for _, weight in values):
        raise ValueError("locus weights must be nonnegative")
    total = sum(weight for _, weight in values)
    if total <= 0:
        raise ValueError("each locus needs positive total weight")
    return [(key, weight / total) for key, weight in values if weight]


def normalized(scores):
    scores = tuple(map(rational, scores))
    if not scores or min(scores) < 0:
        raise ValueError("a row needs nonnegative values")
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


@dataclass
class Study:
    panel: list
    association: dict
    loci: list
    clade_map: dict
    joint: list | None


def unique_fields(items):
    fields = dict(items)
    if len(fields) != len(items):
        raise ValueError("duplicate JSON field")
    return fields


def parse_study(raw):
    if not isinstance(raw, dict) or set(raw) not in (
            {"association", "panel", "loci"}, {"association", "panel", "joint"}):
        raise ValueError("supply association, panel and either loci or joint")
    mapping = raw["association"]
    if not isinstance(mapping, dict):
        raise ValueError("expected an allele-to-species mapping")
    association = {label(a): label(s) for a, s in mapping.items()}
    panel = [(label(item["id"]), parse_species(item["tree"])) for item in raw["panel"]]
    if not panel:
        raise ValueError("the candidate panel is empty")
    names = set(species_tips(panel[0][1]))
    topology_clades = {}
    by_clade = {}
    for name, tree in panel:
        if tree.x != 1:
            raise ValueError("omit the stem above the root")
        tips = species_tips(tree)
        if len(set(tips)) != len(tips) or set(tips) != names:
            raise ValueError("all candidates need the same distinct species labels")
        shape = frozenset(clades(tree))
        if topology_clades.setdefault(name, shape) != shape or by_clade.setdefault(shape, name) != name:
            raise ValueError("parameterizations of one topology must share one unique panel ID")

    def read_gene(data):
        gene = parse_gene(data)
        tips = gene_tips(gene)
        if len(set(tips)) != len(tips) or any(association.get(a) not in names for a in tips):
            raise ValueError("each gene label must be unique within its tree and map to one panel species")
        return gene

    joint = None
    if "joint" in raw:
        blocks = []
        for item in raw["joint"]:
            if not isinstance(item["genes"], list):
                raise ValueError("expected a list of rooted gene trees per block")
            block = tuple(map(read_gene, item["genes"]))
            if not block or (blocks and len(block) != len(blocks[0][0])):
                raise ValueError("all blocks must have equal positive numbers of loci")
            blocks.append((block, item["weight"]))
        joint = weighted(blocks)
        marginal = [Counter() for _ in joint[0][0]]
        for block, mass in joint:
            for counts, tree in zip(marginal, block, strict=True):
                counts[tree] += mass
        loci = [list(counts.items()) for counts in marginal]
    else:
        loci = [weighted((read_gene(item["gene"]), item["weight"]) for item in table)
                for table in raw["loci"]]
        if not loci:
            raise ValueError("at least one locus is required")
    return Study(panel, association, loci, topology_clades, joint)


def study_from_file(path):
    raw = json.loads(path.read_text(encoding="utf-8"), parse_float=Decimal,
                     object_pairs_hook=unique_fields)
    return parse_study(raw)


def load_data(filepath):
    study = study_from_file(filepath)
    if study.joint is not None:
        raise ValueError("joint blocks require study_from_file")
    return study.panel, study.association, study.loci, study.clade_map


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


def duration(x):
    """Convert a positive rational retention to a binary64 coalescent length."""
    if x == 0:
        raise ValueError("Mesquite needs finite lengths, so each retention must be positive")
    if x == 1:
        return "0"
    t = -log1p(float(x-1)) if 2*x >= 1 else log(x.denominator) - log(x.numerator)
    if not isfinite(t) or t <= 0:
        raise ValueError("retention requires precision beyond binary64")
    return format(t, ".17g")


def species_newick(tree, root=True):
    body = quote(tree.tip) if tree.tip is not None else "(" + ",".join(
        species_newick(child, False) for child in tree.children) + ")"
    return body if root else body + ":" + duration(tree.x)


def sample(loci, joint, rng):
    if joint is not None:
        return draw(joint, rng)
    return tuple(draw(table, rng) for table in loci)


def export_blocks(species_names, association, loci, repetitions, seed, panel=None, joint=None):
    """Rooted NEXUS blocks. A supplied species panel includes all finite branch durations."""
    if repetitions < 1:
        raise ValueError("at least one replicate is required")
    alleles = sorted({a for table in loci for gene, _ in table for a in gene_tips(gene)})
    for names in (species_names, alleles):
        if (len({s.casefold() for s in names}) != len(names) or
                any(not re.fullmatch(r"[A-Za-z][A-Za-z0-9_.-]*", s) for s in names)):
            raise ValueError("NEXUS needs case-distinct portable labels starting with a letter")
    if len(species_names) < 2 or len(alleles) < 2 or any(
            len(gene_tips(gene)) < 2 for table in loci for gene, _ in table):
        raise ValueError("NEXUS export requires at least two tips per tree")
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
    if panel:
        lines.extend(("BEGIN TREES;", " TITLE Models;", " LINK TAXA=SpeciesTaxa;"))
        for index, (_, tree) in enumerate(panel, 1):
            lines.append(f" TREE Model_{index} = [&R] " + species_newick(tree) + ";")
        lines.append("END;")
    rng = Random(seed)
    for r in range(1, repetitions + 1):
        lines.extend(("BEGIN TREES;", f" TITLE Replicate_{r};", " LINK TAXA=GeneTaxa;"))
        for index, gene in enumerate(sample(loci, joint, rng), 1):
            lines.append(f" TREE Locus_{index} = [&R] " + newick(gene) + ";")
        lines.append("END;")
    return "\n".join(lines) + "\n"


def export_study(study, repetitions, seed):
    names = sorted(species_tips(study.panel[0][1]))
    return export_blocks(names, study.association, study.loci, repetitions, seed,
                         study.panel, study.joint)


def majority_tree(names, frequencies):
    """Rooted, possibly multifurcating hierarchy from strict majorities."""
    groups = {frozenset(clade) for clade, freq in frequencies.items() if freq > F(1, 2)}
    if any(a & b and not (a <= b or b <= a) for a in groups for b in groups):
        raise ValueError("incompatible majority clades")
    groups.update(frozenset((name,)) for name in names)

    def rec(group):
        if len(group) == 1:
            return next(iter(group))
        children = sorted((g for g in groups if g < group and
                           not any(g < h < group for h in groups)), key=min)
        return [rec(g) for g in children]

    return rec(frozenset(names))


def product_row(rows):
    return tuple(prod(xs, start=F(1)) for xs in zip(*rows, strict=True))


def vector_function(study):
    @cache
    def vector(gene):
        return tuple(topology_probability(species, gene, study.association)
                     for _, species in study.panel)
    return vector


def exact_distribution(study, vector):
    if study.joint is None:
        return score_distribution([[(vector(gene), mass) for gene, mass in locus]
                                   for locus in study.loci])
    distribution = Counter()
    for block, mass in study.joint:
        distribution[normalized(product_row(tuple(map(vector, block))))] += mass
    return distribution


def summarize(study, vector):
    distribution = exact_distribution(study, vector)
    if sum(distribution.values()) != 1 or min(distribution.values()) < 0:
        raise ArithmeticError("invalid score law")
    frequencies = topology_frequencies(distribution, [name for name, _ in study.panel])
    support = Counter()
    for name, mass in frequencies.items():
        if name is not None:
            for clade in study.clade_map[name]:
                support[clade] += mass
    return {
        "draw": "joint" if study.joint is not None else "independent",
        "topologies": {name: str(frequencies[name]) for name in sorted(study.clade_map)},
        "zero_likelihood": str(frequencies[None]),
        "clades": [{"labels": names, "frequency": str(f)} for names, f in sorted(support.items())],
        "majority_tree": majority_tree(species_tips(study.panel[0][1]), support),
        "score_vectors": len(distribution),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--export", type=Path, help="write a new NEXUS file with panel and replicate blocks")
    parser.add_argument("--repetitions", type=int, default=100)
    parser.add_argument("--seed", type=int, default=1)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--topology", help="attained coupling bounds for a panel ID")
    group.add_argument("--clade", nargs="+", help="attained coupling bounds for a nontrivial proper clade")
    group.add_argument("--zero", action="store_true", help="attained coupling bounds for zero likelihood")
    args = parser.parse_args()
    study = study_from_file(args.input)
    vector = vector_function(study)
    bounds = args.topology is not None or args.clade or args.zero
    if args.export:
        nexus = export_study(study, args.repetitions, args.seed)
        with args.export.open("x", encoding="utf-8") as out:
            out.write(nexus)
        if not bounds:
            return
    result = summarize(study, vector)
    if bounds:
        from bounds import event_interval
        result["marginal_bounds"] = event_interval(study, vector, args.topology, args.clade)
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
