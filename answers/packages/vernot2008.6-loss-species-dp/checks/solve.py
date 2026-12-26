"""Rooted species-tree loss parsimony under Vernot's hard-polytomy criterion."""

import argparse
from dataclasses import dataclass
import json
import sys


@dataclass(frozen=True)
class Gene:
    support: tuple
    children: tuple
    parent: tuple


def compile_gene(tree, leaves):
    support, children, parent = [], [], []

    def visit(node):
        if isinstance(node, str):
            if node not in leaves:
                raise ValueError(f"Unknown species {node!r}")
            pair = None
            taxa = leaves[node]
        else:
            if not isinstance(node, list) or len(node) != 2:
                raise ValueError("Gene trees must be nested binary lists of species labels")
            left, right = map(visit, node)
            pair = (left, right)
            taxa = support[left] | support[right]
        index = len(support)
        support.append(taxa)
        children.append(pair)
        parent.append(None)
        if pair is not None:
            for child in pair:
                parent[child] = index
        return index

    visit(tree)
    return Gene(tuple(support), tuple(children), tuple(parent))


def occupancy(support, parts):
    return sum(1 << i for i, part in enumerate(parts) if part & support)


def compressed_value(summary, missing):
    base, free = summary
    return base + int(bool(missing & ~free))


def compressed_join(left, right, left_support, right_support, universe):
    """The fixed-tree PCC compression proved in repository package vernot2008.2."""
    l_base, l_free = left
    r_base, r_free = right
    if not left_support & right_support:
        return l_base + r_base, l_free | r_free
    pay_left = bool((right_support & ~left_support) & ~l_free)
    pay_right = bool((left_support & ~right_support) & ~r_free)
    free = (universe if pay_left else l_free) & (universe if pay_right else r_free)
    return l_base + r_base + pay_left + pay_right, free


def local_loss(gene, clade, parts):
    degree = len(parts)
    universe = (1 << degree) - 1
    inside = [not bool(s & ~clade) for s in gene.support]
    hits = [occupancy(s, parts) if contained else 0
            for s, contained in zip(gene.support, inside)]
    mapped = [h.bit_count() >= 2 for h in hits]
    summary = [(0, 0)] * len(hits)
    total = 0
    for index, (h, pair, parent) in enumerate(zip(hits, gene.children, gene.parent)):
        if h.bit_count() == 1 and parent is not None and not inside[parent]:
            total += 1
        if not mapped[index]:
            continue
        left, right = pair
        left_support, right_support = hits[left], hits[right]
        if degree == 2:
            if left_support & right_support:
                total += int(bool(h & ~left_support)) + int(bool(h & ~right_support))
            continue
        summary[index] = compressed_join(
            summary[left], summary[right], left_support, right_support, universe
        )
        if parent is None or not mapped[parent]:
            total += compressed_value(summary[index], universe & ~h)
    return total


def partitions(clade, degree):
    """Generate unordered child partitions by restricted growth in taxon order."""
    parts = []

    def extend(remaining):
        if not remaining:
            if len(parts) >= 2:
                yield tuple(parts)
            return
        first = remaining & -remaining
        rest = remaining ^ first
        for index in range(len(parts)):
            parts[index] |= first
            yield from extend(rest)
            parts[index] ^= first
        if len(parts) < degree:
            parts.append(first)
            yield from extend(rest)
            parts.pop()

    yield from extend(clade)


def specified_partitions(clade, degree, feasible_by_taxon, feasible):
    """Skip child sets absent from the feasible-clade list."""
    parts = []

    def extend(remaining):
        if not remaining:
            if len(parts) >= 2:
                yield tuple(parts)
            return
        if len(parts) + 1 == degree:
            if remaining in feasible and parts:
                yield (*parts, remaining)
            return
        first = remaining & -remaining
        for child in feasible_by_taxon[first]:
            if child & remaining == child and child < clade:
                parts.append(child)
                yield from extend(remaining ^ child)
                parts.pop()

    yield from extend(clade)


def infer(taxa, gene_trees, max_degree=None, allowed_clades=None, required_clades=()):
    if not taxa or len(taxa) != len(set(taxa)) or not all(isinstance(t, str) for t in taxa):
        raise ValueError("Taxa must be a nonempty sequence of distinct strings")
    if max_degree is not None and max_degree < 2:
        raise ValueError("The maximum outdegree must be at least two")
    leaves = {name: 1 << i for i, name in enumerate(taxa)}
    full = (1 << len(taxa)) - 1
    degree = len(taxa) if max_degree is None else min(max_degree, len(taxa))
    genes = tuple(compile_gene(tree, leaves) for tree in gene_trees)

    def to_mask(group):
        mask = 0
        for name in group:
            if name not in leaves:
                raise ValueError(f"Unknown species {name!r} in clade")
            mask |= leaves[name]
        if not mask:
            raise ValueError("A clade cannot be empty")
        return mask

    required = {to_mask(c) for c in required_clades}
    states = range(1, full + 1)
    if allowed_clades is not None:
        allowed = {to_mask(c) for c in allowed_clades}
        allowed.update(leaves.values())
        allowed.add(full)
        states = sorted(allowed)

    best = {}
    trees = {}
    counts = {}
    by_taxon = {v: [] for v in leaves.values()}
    for clade in states:
        if any((clade & r) not in (0, r, clade) for r in required):
            continue
        if clade.bit_count() == 1:
            best[clade] = 0
            trees[clade] = taxa[clade.bit_length() - 1]
            counts[clade] = 1
            by_taxon[clade].append(clade)
            continue
        choices = (partitions(clade, degree) if allowed_clades is None
                   else specified_partitions(clade, degree, by_taxon, best))
        for parts in choices:
            if any(part not in best for part in parts):
                continue
            if any(r != clade and r & clade == r
                   and not any(r & part == r for part in parts) for r in required):
                continue
            value = sum(best[part] for part in parts)
            value += sum(local_loss(gene, clade, parts) for gene in genes)
            if clade not in best or value <= best[clade]:
                multiplicity = 1
                for part in parts:
                    multiplicity *= counts[part]
                if clade not in best or value < best[clade]:
                    best[clade] = value
                    trees[clade] = [trees[part] for part in parts]
                    counts[clade] = multiplicity
                else:
                    counts[clade] += multiplicity
        if clade in best:
            for leaf in by_taxon:
                if clade & leaf:
                    by_taxon[leaf].append(clade)
    return {
        "minimum_losses": best.get(full),
        "species_tree": trees.get(full),
        "optimal_trees": counts.get(full, 0),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", help="JSON instance (defaults to standard input)")
    args = parser.parse_args()
    if args.input is None:
        data = json.load(sys.stdin)
    else:
        with open(args.input, encoding="utf-8") as stream:
            data = json.load(stream)
    print(json.dumps(infer(**data), indent=2))


if __name__ == "__main__":
    main()
