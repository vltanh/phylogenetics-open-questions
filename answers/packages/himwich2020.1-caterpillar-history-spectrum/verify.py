"""Independent enumeration of labelled gene trees and their edge assignments."""

from collections import Counter
from itertools import combinations_with_replacement, permutations
from math import factorial

from spectrum import fixed_spectrum, inverse_spectrum, multiplicity, subshape_count, witness


def count_histories(gene):
    n = len(gene)
    species_edges = [set(range(k)) for k in range(2, n + 1)]
    descendants = [set(gene[:k]) for k in range(2, n + 1)]
    ways = [1] + [0] * (n - 2)
    for clade in descendants:
        new = []
        total = 0
        for edge, previous in zip(species_edges, ways):
            total += previous
            new.append(total if clade <= edge else 0)
        ways = new
    count = sum(ways)
    if n <= 6:
        literal = sum(all(descendants[i] <= species_edges[e] for i, e in enumerate(assignment))
                      for assignment in combinations_with_replacement(range(n - 1), n - 1))
        assert count == literal
    return count


def shape_from_gene(gene):
    n = len(gene)
    widths = [n - 1 - max(gene[:j]) for j in range(2, n + 1)]
    return tuple(w for w in widths if w)


def main():
    for n in range(2, 9):
        spectrum = Counter()
        shapes = Counter()
        for gene in permutations(range(n)):
            if gene[0] > gene[1]:
                continue
            count = count_histories(gene)
            shape = shape_from_gene(gene)
            assert subshape_count(shape) == count
            spectrum[count] += 1
            shapes[shape] += 1
        assert spectrum == fixed_spectrum(n)
        for shape, freq in shapes.items():
            assert freq == multiplicity(n, shape)
            assert shape_from_gene(witness(n, shape)) == shape
        print(f"n={n}: all {sum(spectrum.values()):,} labelled gene trees, "
              f"{len(shapes)} diagrams, {len(spectrum)} distinct counts.")
    limit = 500
    table = inverse_spectrum(limit)
    assert set(table) == set(range(1, limit + 1))
    for t, (n, shape) in table.items():
        gene = witness(n, shape)
        assert sorted(gene) == list(range(n))
        assert count_histories(gene) == t
    # This comparison enumerates staircase shapes directly, with no corner budgets.
    for n in range(2, 13):
        counts = fixed_spectrum(n)
        assert sum(counts.values()) == factorial(n) // 2
        assert {t for t in counts if t <= limit} == {t for t, (m, _) in table.items() if m <= n}
    print(f"All {limit} inverse witnesses checked, and minimum orders cross-checked through n=12.")


if __name__ == "__main__":
    main()
