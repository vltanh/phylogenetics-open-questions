"""Check fixed-state parity for every phase on small symbolic instances."""
from itertools import combinations, combinations_with_replacement, product

from phase import parity_constraints, state_tree_columns


def direct_columns(alleles, root):
    """Enumerate connected edge sets and derive split sides by deletion."""
    def component(edges, removed):
        seen = {root}
        while True:
            expanded = seen | {
                v for edge in edges if edge != removed and seen.intersection(edge)
                for v in edge
            }
            if expanded == seen:
                return seen
            seen = expanded

    for edges in combinations(tuple(combinations(alleles, 2)), len(alleles) - 1):
        if component(edges, None) == set(alleles):
            yield frozenset(frozenset(set(alleles) - component(edges, e)) for e in edges)


def compatible(genotypes, columns, variables, phase_bits):
    phased = [tuple(False for _ in columns)]
    for row, genotype in enumerate(genotypes):
        for chromosome in (0, 1):
            phased.append(tuple(
                genotype[site][chromosome ^ ((phase_bits >> variables[row, site]) & 1)] in side
                if (row, site) in variables else genotype[site][0] in side
                for site, side in columns
            ))
    return all(len({(row[i], row[j]) for row in phased}) < 4
               for i, j in combinations(range(len(columns)), 2))


def extensions_exist(equations, phase_bits, phase_count):
    all_count = max((mask.bit_length() for mask, _ in equations), default=phase_count)
    auxiliary_count = max(0, all_count - phase_count)
    for aux in range(1 << auxiliary_count):
        bits = phase_bits | (aux << phase_count)
        if all(((mask & bits).bit_count() % 2) == rhs for mask, rhs in equations):
            return True
    return False


def main():
    for size in range(1, 6):
        alleles = tuple(range(size))
        for root in alleles:
            emitted = [frozenset(cols) for cols in state_tree_columns(alleles, root)]
            expected = set(direct_columns(alleles, root))
            assert len(emitted) == len(expected) and set(emitted) == expected

    first = tuple(combinations_with_replacement((0, 1, 2), 2))
    second = tuple(combinations_with_replacement((4, 5), 2))
    for cells in product(first, second, first, second):
        genotypes = (cells[:2], cells[2:])
        variables = {key: j for j, key in enumerate(
            (row, site) for row, genotype in enumerate(genotypes)
            for site, (a, b) in enumerate(genotype) if a != b
        )}
        allele_sets = tuple(tuple(sorted({root} | {a for g in genotypes for a in g[site]}))
                            for site, root in enumerate((2, 5)))
        for sides in product(*(direct_columns(alleles, root)
                               for alleles, root in zip(allele_sets, (2, 5)))):
            columns = tuple((site, side) for site, parts in enumerate(sides) for side in parts)
            equations = tuple(parity_constraints(genotypes, columns, variables))
            for bits in range(1 << len(variables)):
                assert (extensions_exist(equations, bits, len(variables))
                        == compatible(genotypes, columns, variables, bits))
    print("Explicit allele-tree edge sets and all small fixed-phase parity cases agree.")


if __name__ == "__main__":
    main()
