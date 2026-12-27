"""Induced-tree deep coalescence and rooted triplet inconsistency."""

from pathlib import Path
import sys

companion = Path(__file__).resolve().parents[2] / "zhang2011.3-mdc-kernel" / "checks"
sys.path.insert(0, str(companion))

from mdc_kernel import canonical, dc, leaves, proper


def restrict(tree, taxa):
    if isinstance(tree, str):
        return tree if tree in taxa else None
    a = restrict(tree[0], taxa)
    b = restrict(tree[1], taxa)
    if a is None:
        return b
    if b is None:
        return a
    return canonical(a, b)


def induced_dc(gene, species):
    taxa = leaves(gene)
    if not taxa <= leaves(species):
        raise ValueError("every gene taxon must occur in the species tree")
    return dc(gene, restrict(species, taxa))


def inconsistent(gene, species):
    taxa = leaves(gene)
    if len(taxa) != 3 or not taxa <= leaves(species):
        raise ValueError("expected a rooted triplet on three taxa from the species tree")
    return int(proper(gene) != proper(restrict(species, taxa)))


def total_costs(genes, species):
    weights = [(induced_dc(gene, species), inconsistent(gene, species)) for gene in genes]
    return sum(pair[0] for pair in weights), sum(pair[1] for pair in weights)
