"""Exact rooted multiallelic perfect-phylogeny haplotyping."""
from collections import Counter
from dataclasses import dataclass
from heapq import heapify, heappop, heappush
from itertools import combinations, product


@dataclass(frozen=True)
class Phasing:
    haplotypes: tuple
    clades: tuple
    parents: tuple
    states: tuple


def state_tree_columns(alleles, root):
    """Yield the ordered lists of non-root sides of all labelled allele trees."""
    if len(alleles) == 1:
        yield ()
        return
    for sequence in product(alleles, repeat=len(alleles) - 2):
        degree = Counter(sequence)
        leaves = [a for a in alleles if not degree[a]]
        heapify(leaves)
        neighbors = {a: [] for a in alleles}
        for a in sequence:
            b = heappop(leaves)
            neighbors[a].append(b)
            neighbors[b].append(a)
            degree[a] -= 1
            if not degree[a]:
                heappush(leaves, a)
        a, b = leaves
        neighbors[a].append(b)
        neighbors[b].append(a)

        parents = {root: None}
        traversal = [root]
        for v in traversal:
            for child in neighbors[v]:
                if child != parents[v]:
                    parents[child] = v
                    traversal.append(child)
        subtrees = {a: {a} for a in alleles}
        cols = []
        for v in reversed(traversal[1:]):
            cols.append(frozenset(subtrees[v]))
            subtrees[parents[v]].update(subtrees[v])
        yield tuple(cols)


def select_columns(allele_sets, root):
    sources = [state_tree_columns(alleles, r) for alleles, r in zip(allele_sets, root)]
    selected = [()] * len(sources)
    site = 0
    while site >= 0:
        if site == len(sources):
            yield tuple(selected)
            site -= 1
            continue
        columns = next(sources[site], None)
        if columns is None:
            sources[site] = state_tree_columns(allele_sets[site], root[site])
            site -= 1
        else:
            selected[site] = columns
            site += 1


def parity_constraints(genotypes, columns, variables):
    """For fixed allele splits, stream F2 equations as (mask, right side)."""
    next_index = len(variables)
    binary = []
    for site, side in columns:
        binary.append(tuple(tuple(a in side for a in row[site]) for row in genotypes))
    for i, j in combinations(range(len(columns)), 2):
        site_i, site_j = columns[i][0], columns[j][0]
        present = 1  # The prescribed ancestral haplotype has gamete 00.
        phase = []
        for g, ((a, b), (c, d)) in enumerate(zip(binary[i], binary[j])):
            if a != b and c != d:
                mask = (1 << variables[g, site_i]) ^ (1 << variables[g, site_j])
                phase.append((mask, a ^ c))
            else:
                present |= (1 << (2 * a + c)) | (1 << (2 * b + d))
        if present == 15:
            yield 0, 1
            return
        if not phase:
            continue
        diagonal_ok = (present | 0b1001) != 15
        off_diagonal_ok = (present | 0b0110) != 15
        if not (diagonal_ok or off_diagonal_ok):
            yield 0, 1
            return
        aux = 1 << next_index
        next_index += 1
        if not (diagonal_ok and off_diagonal_ok):
            yield aux, not diagonal_ok
        for row, const in phase:
            yield row ^ aux, const


def solve_parity(equations):
    """Incremental binary elimination. Free variables are set to zero."""
    pivots = {}
    for mask, rhs in equations:
        while mask:
            i = mask.bit_length() - 1
            if i not in pivots:
                pivots[i] = mask, rhs
                break
            row, value = pivots[i]
            mask ^= row
            rhs ^= value
        if not mask and rhs:
            return None
    values = 0
    for i, (mask, rhs) in sorted(pivots.items()):
        if (mask & values).bit_count() % 2 != rhs:
            values |= 1 << i
    return values


def encode_tree(haplotypes, allele_sets, selected_columns):
    """Build the laminar cluster tree and assign the connected allele states."""
    full = frozenset(range(len(haplotypes)))
    clusters = {full} | {frozenset({i}) for i in full}
    site_clusters = []
    for site, sides in enumerate(selected_columns):
        parts = tuple(frozenset(i for i in full if haplotypes[i][site] in side) for side in sides)
        clusters.update(parts)
        site_clusters.append(parts)
    nodes = tuple(sorted(clusters, key=lambda c: (-len(c), tuple(sorted(c)))))
    parents = (None,) + tuple(
        min((i for i, sup in enumerate(nodes[:j]) if node < sup), key=lambda i: len(nodes[i]))
        for j, node in enumerate(nodes[1:], 1)
    )
    inverse_codes = [
        {tuple(allele in side for side in sides): allele for allele in alleles}
        for alleles, sides in zip(allele_sets, selected_columns)
    ]
    states = tuple(
        tuple(decoder[tuple(node <= part for part in parts)] for decoder, parts in
              zip(inverse_codes, site_clusters))
        for node in nodes
    )
    return Phasing(haplotypes, nodes, parents, states)


def phase(genotypes, root):
    """Return phased leaves (including the final root anchor) and a labelled tree."""
    if not genotypes:
        raise ValueError("At least one genotype is required")
    if any(len(g) != len(root) or any(len(pair) != 2 for pair in g) for g in genotypes):
        raise ValueError("Every cell must supply a pair of alleles")
    genotypes = tuple(tuple(tuple(sorted(pair)) for pair in g) for g in genotypes)
    allele_sets = [
        sorted({root[c]} | {a for g in genotypes for a in g[c]}) for c in range(len(root))
    ]
    variables = {entry: i for i, entry in enumerate(
        (g, c) for g, row in enumerate(genotypes) for c, (a, b) in enumerate(row) if a != b
    )}

    for selected in select_columns(allele_sets, root):
        columns = [(site, side) for site, sides in enumerate(selected) for side in sides]
        result = solve_parity(parity_constraints(genotypes, columns, variables))
        if result is None:
            continue
        rows = []
        for g, row in enumerate(genotypes):
            order = [(result >> variables[g, c]) & 1 if (g, c) in variables else 0
                     for c in range(len(root))]
            rows.extend(tuple(pair[bit ^ b] for pair, bit in zip(row, order))
                        for b in range(2))
        return encode_tree(tuple(rows) + (tuple(root),), allele_sets, selected)
    return None
