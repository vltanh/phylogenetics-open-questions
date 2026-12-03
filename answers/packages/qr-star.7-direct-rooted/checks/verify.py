#!/usr/bin/env python3
"""Check exact ordinal reconstruction and local likelihood-free decoding."""

from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import ceil

from direct_rooted import (
    UPSTREAM, canonical, estimate, load_tables, outgroup, quintet_from_counts, read_newick, reconstruct,
)

expected = "81a5622f8d22db4a1938dc2e1793745a9755417d7f216026bdf8419ff6b260e9"
if sha256((UPSTREAM / "verify_msc.py").read_bytes()).hexdigest() != expected:
    raise ValueError("Unexpected version of the upstream MSC verifier")

from verify_msc import kingman_law


def all_trees(taxa):
    if len(taxa) == 1:
        yield taxa[0]
        return
    first, *rest = taxa
    for assignment in product((False, True), repeat=len(rest)):
        side_a = (first, *(v for v, flag in zip(rest, assignment) if flag))
        side_b = tuple(v for v, flag in zip(rest, assignment) if not flag)
        if side_b:
            for left in all_trees(side_a):
                for right in all_trees(side_b):
                    yield canonical((left, right))


def check_ordinal():
    verified = 0
    for n in range(3, 8):
        qmax = (n - 2)*(2*n - 4).bit_length()
        for truth in all_trees(tuple(range(n))):
            queries = []

            def answer(*triple):
                queries.append(triple)
                return outgroup(truth, triple)

            assert reconstruct(tuple(range(n)), answer) == truth
            assert len(queries) <= qmax
            verified += 1
    assert verified == 11463
    return verified


def check_table():
    records, _, index = load_tables()
    count = 0
    for true in records:
        equal = {frozenset((i, j)) for i, j in true["equal_pairs"]}
        greater = set(true["greater_pairs"])
        for false in records:
            if false is true:
                continue
            assert any(frozenset((i, j)) in equal or (j, i) in greater
                       for i, j in false["greater_pairs"]) or any(
                           (i, j) in greater or (j, i) in greater for i, j in false["equal_pairs"])
            count += 1
    assert count == 10920
    checks = 0
    for true in records:
        T = canonical(true["tree"])
        p = kingman_law(T, (Fraction(1, 2),)*3, index)
        g = min(p[i] - p[j] for i, j in true["greater_pairs"])
        assert g > 0
        assert all(p[i] == p[j] for i, j in true["equal_pairs"])
        m = ceil(20/g)
        counts = [int(value*m) for value in p]
        for i in range(m - sum(counts)):
            counts[i] += 1
        chosen = quintet_from_counts(counts, records, g/2)
        assert chosen == T
        checks += 1
    return count, checks


def check_newick():
    records, _, index = load_tables()
    shapes = [((((0, 1), 2), 3), 4), (((0, 1), 2), (3, 4)), (((0, 1), (3, 4)), 2)]
    newicks = [None]*15
    for cherries, i in index.items():
        a, b = sorted(tuple(sorted(pair)) for pair in cherries)
        (c,) = set(range(5)) - set(a) - set(b)
        newicks[i] = f"(({a[0]},{a[1]}),({b[0]},{b[1]}),{c});"
    topologies = read_newick("".join(newicks))
    for shape in shapes:
        law = kingman_law(canonical(shape), (Fraction(1, 2),)*3, index)
        row = next(row for row in records if canonical(row["tree"]) == canonical(shape))
        g = min(law[i] - law[j] for i, j in row["greater_pairs"])
        m = ceil(20/g)
        counts = [int(m*p) for p in law]
        for i in range(m - sum(counts)):
            counts[i] += 1
        genes = [tree for tree, k in zip(topologies, counts) for _ in range(k)]
        result, _, quintets = estimate(genes, g/2)
        expected = canonical(relabel(shape))
        assert result == expected and quintets == 1, (result, expected)
    return len(shapes)


def relabel(tree):
    if not isinstance(tree, tuple):
        return str(tree)
    return tuple(map(relabel, tree))


if __name__ == "__main__":
    ordered_pairs, laws = check_table()
    print({"ordinal_trees": check_ordinal(), "signature_comparisons": ordered_pairs,
           "local_Kingman_laws": laws, "end_to_end_Newick_cases": check_newick()})
