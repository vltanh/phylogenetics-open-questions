#!/usr/bin/env python3
"""Check exact probabilities and deterministic ties on synthetic trees."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import lcm

from direct_rooted import (
    canonical, estimate, load_tables, newick, outcome, quintet_from_counts,
    read_newick, reconstruct,
)
from verify import kingman_law
from verify_msc import ancestral, evolve


def label_paths(tree, depth=0, bits=()):
    if isinstance(tree, tuple):
        left, right = tree
        return (label_paths(left, depth + 1, (*bits, 0)) |
                label_paths(right, depth + 1, (*bits, 1)))
    return {tree: bits}


def literal_outgroup(tree, triple):
    paths = label_paths(tree)

    def pair_depth(pair):
        left, right = (paths[taxon] for taxon in pair)
        return next((i for i, sides in enumerate(zip(left, right))
                     if sides[0] != sides[1]), min(len(left), len(right)))

    sisters = max(combinations(triple, 2), key=pair_depth)
    return next(x for x in triple if x not in sisters)


def independent_gene_law(tree, parameters):
    """Enumerate exact rooted histories and retain each unrooted full topology."""
    lengths = iter(parameters)

    def descending(node, at_root=False):
        if not isinstance(node, tuple):
            return {(node,): Fraction(1)}
        merge = defaultdict(Fraction)
        left, right = (descending(child) for child in node)
        for a, first in left.items():
            for b, second in right.items():
                merge[tuple(sorted((*a, *b), key=repr))] += first * second
        if at_root:
            return merge
        z = next(lengths)
        post = defaultdict(Fraction)
        for forest, mass in merge.items():
            for remaining, probability in evolve(forest, z):
                post[remaining] += mass * probability
        return post

    law = defaultdict(Fraction)
    for forest, mass in descending(tree, True).items():
        for gene, probability in ancestral(forest):
            law[gene] += mass * probability
    assert sum(law.values()) == 1 and next(lengths, None) is None
    return law


def test_shared_quintets():
    """Compare restricted full-tree laws with analytic marginal laws."""
    taxa = tuple("abcdef")
    tree = canonical((("a", ("d", "f")), ("c", ("b", "e"))))
    parameters = (Fraction(3, 4), Fraction(2, 3), Fraction(4, 5), Fraction(3, 5))
    full_law = independent_gene_law(tree, parameters)
    records, _, topology_index = load_tables()
    laws = {quintet: [Fraction(0)] * 15 for quintet in combinations(taxa, 5)}
    for gene, mass in full_law.items():
        full_gene, = read_newick(newick(gene) + ";")
        for quintet, law in laws.items():
            law[outcome(full_gene, quintet, topology_index)] += mass
    # For the restriction dropping c, suppress the common ancestor of b and e and c.
    # Its edge is merged into the b-e cherry edge before comparison.
    q = tuple("abdef")
    named = (("a", ("d", "f")), ("b", "e"))
    index = {taxon: i for i, taxon in enumerate(q)}

    def relabel(tree):
        return tuple(map(relabel, tree)) if isinstance(tree, tuple) else index[tree]

    marginal = canonical(relabel(named))
    a, b, c, d = parameters
    assert laws[q] == kingman_law(marginal, (a, b, c * d), topology_index)

    path = []
    margins = []
    decoded = {}
    for quintet, probabilities in laws.items():
        denominator = 1
        for probability in probabilities:
            denominator = lcm(denominator, probability.denominator)
        counts = tuple(int(probability * denominator) for probability in probabilities)
        # Find the row independently by exact population equalities and strict orders.
        matches = [row for row in records if
                   all(probabilities[i] == probabilities[j] for i, j in row["equal_pairs"]) and
                   all(probabilities[i] > probabilities[j] for i, j in row["greater_pairs"])]
        assert len(matches) == 1
        row, = matches
        gap = min(probabilities[i] - probabilities[j] for i, j in row["greater_pairs"])
        margins.append(gap)
        decoded[quintet] = (counts, canonical(row["tree"]))
    margin = min(margins) / 2

    def triple(x, a, b):
        path.append((x, a, b))
        requested = {x, a, b}
        padding = [i for i in taxa if i not in requested][:2]
        quintet = tuple(sorted(requested.union(padding)))
        counts, expected = decoded[quintet]
        inferred = quintet_from_counts(counts, records, margin)
        assert inferred == expected
        result = quintet[literal_outgroup(inferred, tuple(quintet.index(i) for i in requested))]
        assert result == literal_outgroup(tree, (x, a, b))
        return result

    assert reconstruct(taxa, triple) == tree
    assert len(path) <= (len(taxa) - 2) * (2 * len(taxa) - 4).bit_length()
    # Off-path answers cannot affect a deterministic execution with the true replies on its path.
    on_path = {query: literal_outgroup(tree, query) for query in path}
    actual_path = []

    def replies(*query):
        actual_path.append(query)
        return on_path.get(query, max(query))
    assert reconstruct(taxa, replies) == tree
    assert actual_path == path


def test_ties_and_budgets():
    records, _, _ = load_tables()
    assert all(row["greater_pairs"] for row in records)
    # All candidate scores tie at the margin on the uniform empirical vector.
    assert quintet_from_counts((7,) * 15, records, Fraction(3, 19)) == canonical(records[0]["tree"])
    taxa = tuple("abcde")
    budget = (len(taxa) - 2) * (2 * len(taxa) - 4).bit_length()
    outputs = set()
    for choices in product(range(3), repeat=budget):
        calls = 0

        def oracle(*query):
            nonlocal calls
            response = query[choices[calls]]
            calls += 1
            return response

        result = reconstruct(taxa, oracle)
        assert set(label_paths(result)) == set(taxa)
        assert calls <= budget
        outputs.add(result)
    assert len(outputs) == len(records)


def test_newick():
    first = "(('a a':0,b),('c''c',d),e)[tag]internal:1;"
    second = "(('a a',b),(('c''c',d),e));"
    genes = read_newick(first + second)
    assert len(genes) == 2
    _, _, index = load_tables()
    quintet = tuple(sorted(genes[0].taxa))
    assert outcome(genes[0], quintet, index) == outcome(genes[1], quintet, index)
    assert estimate(genes, 1) == estimate(genes, Fraction(1))
    for malformed in ("(a,b,);", "(a,b,c,d,e);", "((a,a),(c,d),e);",
                      "((a,b),(c,d),e:-1);", "((a,b),(c,d),e)"):
        try:
            read_newick(malformed)
        except ValueError:
            pass
        else:
            raise AssertionError("Accepted malformed or nonbinary Newick")
    deepest = "(" * 1298 + "(l0,l1)" + "".join(f",l{i})" for i in range(2, 1300)) + ";"
    deepest_tree, = read_newick(deepest)
    assert len(deepest_tree.taxa) == 1300


if __name__ == "__main__":
    test_shared_quintets()
    test_ties_and_budgets()
    test_newick()
    print("Shared-locus marginal laws, deterministic score ties, insertion bounds and Newick checks passed.")
