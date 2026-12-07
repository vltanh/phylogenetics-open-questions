"""Exact reconciliation costs under local binary resolution laws."""

from collections import defaultdict
from functools import cache
from fractions import Fraction
from math import comb, prod


def local_partitions(mask):
    """Enumerate unordered nonempty splits with the low bit on the left."""
    anchor = mask & -mask
    rest = mask ^ anchor
    right = rest
    while right:
        yield mask ^ right, right
        right = (right - 1) & rest


def kingman(path, full, left, right):
    """Single-population coalescent split probability on daughter lineages."""
    size = full.bit_count()
    return Fraction(2, (size - 1) * comb(size, left.bit_count()))


def binary_tree_count(n):
    return prod(range(1, 2 * n - 2, 2))


def uniform_topologies(path, full, left, right):
    """Root split weights for uniform labeled, unranked rooted topologies."""
    return Fraction(
        binary_tree_count(left.bit_count()) * binary_tree_count(right.bit_count()),
        binary_tree_count(full.bit_count()),
    )


def multiply(left, right, add_d=0, add_l=0, weight=1):
    result = defaultdict(Fraction)
    for (d0, l0), a in left.items():
        for (d1, l1), b in right.items():
            result[d0 + d1 + add_d, l0 + l1 + add_l] += a * b * weight
    return dict(result)


def distribution(gene, species, prior=kingman):
    """Return {(duplications, losses): probability}.

    Trees are nested tuples, and leaves are species labels. The gene tree is
    binary, with repeated species labels allowed. Species leaves are unique.
    For each polytomy, prior(node_path, subset, left, right) gives a probability
    for one canonical split of that subset of original child indices. Distinct
    polytomies are drawn independently.
    """
    labels = {}

    def read_species(node):
        if isinstance(node, tuple):
            if len(node) < 2:
                raise ValueError("an internal species vertex needs two children")
            return tuple(read_species(c) for c in node)
        if node in labels:
            raise ValueError("species leaf labels must be unique")
        bit = 1 << len(labels)
        labels[node] = bit
        return bit

    encoded_species = read_species(species)
    child_pairs = []

    def read_gene(node):
        if isinstance(node, tuple):
            if len(node) != 2:
                raise ValueError("gene tree must be binary")
            left, right = (read_gene(child) for child in node)
            child_pairs.append((left, right))
            return left | right
        if node not in labels:
            raise ValueError("gene leaf has no corresponding species")
        return labels[node]

    read_gene(gene)
    terminal_duplications = sum((a | b).bit_count() == 1 for a, b in child_pairs)
    gene_edges = [(a | b, c) for a, b in child_pairs for c in (a, b)]
    identity = {(0, 0): Fraction(1)}

    @cache
    def crossing_count(clade):
        return sum((child & clade) == child and parent & ~clade != 0
                   for parent, child in gene_edges)

    @cache
    def split_cost(left, right):
        full = left | right
        duplications = speciations = 0
        for a, b in child_pairs:
            union = a | b
            if union & ~full or not (union & left and union & right):
                continue
            if (a & left == a and b & right == b) or (a & right == a and b & left == b):
                speciations += 1
            else:
                duplications += 1
        losses = crossing_count(left) + crossing_count(right) - 2 * speciations
        return duplications, losses

    def traverse(node, path):
        if isinstance(node, int):
            return node, identity

        children = [traverse(c, path + (i,)) for i, c in enumerate(node)]
        if len(children) == 2:
            (left, left_law), (right, right_law) = children
            d, l = split_cost(left, right)
            return left | right, multiply(left_law, right_law, d, l)
        full = (1 << len(children)) - 1

        @cache
        def expand(mask):
            if not mask:
                return 0
            bit = mask & -mask
            return children[bit.bit_length() - 1][0] | expand(mask ^ bit)

        @cache
        def resolve(mask):
            if mask.bit_count() == 1:
                return children[mask.bit_length() - 1][1]
            result = defaultdict(Fraction)
            total = Fraction(0)
            for a, b in local_partitions(mask):
                weight = Fraction(prior(path, mask, a, b))
                if weight < 0:
                    raise ValueError("split probabilities must be nonnegative")
                total += weight
                if not weight:
                    continue
                d, l = split_cost(expand(a), expand(b))
                for costs, mass in multiply(resolve(a), resolve(b), d, l, weight).items():
                    result[costs] += mass
            if total != 1:
                raise ValueError("split probabilities must sum to one at each visited subset")
            return dict(result)

        return expand(full), resolve(full)

    return multiply(identity, traverse(encoded_species, ())[1], terminal_duplications)


def expected_counts(law):
    return tuple(sum(cost[axis] * p for cost, p in law.items()) for axis in (0, 1))
