"""Check the rank and budget statements by exhaustive small-site phasing."""

from itertools import combinations, product
from math import comb
from random import Random

from kernel import kernel, lift


def phase_pairs(genotype):
    homozygous_ones = sum(1 << i for i, value in enumerate(genotype) if value == 1)
    sites = [1 << i for i, value in enumerate(genotype) if value == 2]
    if not sites:
        return [(homozygous_ones, homozygous_ones)]
    mask = sum(sites)
    pairs = []
    for selection in product((0, 1), repeat=len(sites) - 1):
        first = homozygous_ones + sum(selected * site for selected, site in zip(selection, sites[1:]))
        pairs.append((first, first ^ mask))
    return pairs


def compatible(haplotypes, width):
    for i, j in combinations(range(width), 2):
        patterns = {((haplotype >> i) & 1, (haplotype >> j) & 1) for haplotype in haplotypes}
        if len(patterns) == 4:
            return False
    return True


def binary_rank(vectors):
    pivots = {}
    for vector in vectors:
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = vector
                break
            vector ^= pivots[pivot]
    return len(pivots)


def components(vertices, edges):
    labels = {vertex: vertex for vertex in vertices}
    for left, right in edges:
        old, new = labels[left], labels[right]
        if old != new:
            for vertex in vertices:
                if labels[vertex] == old:
                    labels[vertex] = new
    return len(set(labels.values()))


def exhaustive_optima(genotypes, width, check_rank=True):
    forced = {phase_pairs(g)[0][0] for g in genotypes if 2 not in g}
    fixed_edges = list(combinations(forced, 2))
    masks = [sum(1 << i for i, value in enumerate(g) if value == 2) for g in genotypes]
    rank = binary_rank(masks + [left ^ right for left, right in fixed_edges])
    ph_costs, compatible_costs = set(), set()
    for choice in product(*(phase_pairs(g) for g in genotypes)):
        haplotypes = {haplotype for pair in choice for haplotype in pair}
        cost = len(haplotypes)
        ph_costs.add(cost)
        fits_tree = compatible(haplotypes, width)
        if fits_tree:
            compatible_costs.add(cost)
        if check_rank:
            count = components(haplotypes, list(choice) + fixed_edges)
            assert rank <= cost - count
            if fits_tree:
                assert rank == cost - count
                if forced:
                    assert cost + len(forced) <= 2 * rank + 2
                else:
                    assert cost <= 2 * rank

    ph = min(ph_costs)
    if genotypes:
        assert ph >= rank + 1
        for cost in compatible_costs:
            if not forced:
                assert cost <= 2 * ph - 2
            else:
                assert cost + len(forced) <= 2 * ph
    return ph, min(compatible_costs, default=None)


def compress(genotypes, width):
    retained = []
    seen = set()
    for column in zip(*genotypes):
        if all(value == 0 for value in column) or all(value == 1 for value in column):
            retained.append(False)
            continue
        complement = tuple(1 - value if value < 2 else 2 for value in column)
        retained.append(column not in seen)
        seen.update((column, complement))
    if not genotypes:
        retained = [False] * width
    projected = {tuple(value for value, keep in zip(g, retained) if keep) for g in genotypes}
    return projected, sum(retained)


def verify_kernel(rows, width):
    ph, _ = exhaustive_optima(rows, width)
    for budget in range(max(0, ph - 1), ph + 2):
        result = kernel(rows, budget)
        if result is None:
            assert budget < ph
            continue
        reduced, columns = result
        assert len(columns) <= sum(comb(max(0, budget - 1), d) for d in range(1, 4)) + (
            budget * budget * (budget + 1) // 2
        )
        assert len(reduced) <= budget * (budget + 1) // 2
        assert exhaustive_optima(reduced, len(columns))[0] == ph
        for choices in product(*(phase_pairs(g) for g in reduced)):
            phase_assignment = dict(zip(reduced, choices))
            expanded = lift(rows, columns, phase_assignment)
            assert len({h for pair in expanded for h in pair}) == len(
                {h for pair in choices for h in pair}
            )
            assert all(
                genotype == 2 if (left >> j & 1) != (right >> j & 1) else genotype == (left >> j & 1)
                for g, (left, right) in zip(rows, expanded)
                for j, genotype in enumerate(g)
            )


def check_wider():
    # Include all seven nonzero binary patterns on three forced haplotypes so
    # feature compression must retain a basis spanning distinct columns.
    homozygous = tuple(tuple(value >> i & 1 for value in range(1, 8)) for i in range(3))
    assert len(kernel(homozygous, 3)[1]) == 3
    verify_kernel(homozygous, 7)

    # This case is outside the perfect-phylogeny domain and uses the same kernel.
    incompatible = ((0, 0), (0, 1), (1, 0), (1, 1))
    assert exhaustive_optima(incompatible, 2) == (4, None)
    verify_kernel(incompatible, 2)

    # All columns of the first row are heterozygous. At least one is
    # removed even though no retained column matches it up to complementation.
    active_columns = [(2,) + pattern for pattern in product((0, 1), repeat=4)][:12]
    heterozygous = tuple(zip(*active_columns))
    _, kept = kernel(heterozygous, 7)
    equivalents = {active_columns[j] for j in kept}
    equivalents.update(tuple(2 if v == 2 else 1 - v for v in c) for c in tuple(equivalents))
    assert set(active_columns) - equivalents
    verify_kernel(heterozygous, len(active_columns))

    random = Random(20261203)
    for _ in range(80):
        width = random.randint(4, 6)
        rows = tuple({tuple(random.randrange(3) for _ in range(width)) for _ in range(3)})
        verify_kernel(rows, width)


def check_small():
    matrices = 0
    for width in range(4):
        distinct_rows = list(product((0, 1, 2), repeat=width))
        for row_count in range(4):
            for rows in combinations(distinct_rows, row_count):
                optimum = exhaustive_optima(rows, width)
                reduced, columns = compress(rows, width)
                assert exhaustive_optima(reduced, columns) == optimum
                ph, mpph = optimum
                if mpph is not None:
                    for budget in range(max(2, ph), max(2, ph) + 2):
                        assert len(reduced) <= budget * (budget + 1) // 2
                        assert columns <= 4 * budget - 5
                verify_kernel(rows, width)
                matrices += 1
    return matrices


def cycle_rows(n):
    return [
        tuple(2 if column in ((i - 1) % n, i, n + i) else 0 for column in range(2 * n))
        for i in range(n)
    ]


def check_cycles():
    for n in range(3, 8):
        rows = cycle_rows(n)
        assert all(row.count(2) == 3 for row in rows)
        assert all(column.count(2) <= 2 for column in zip(*rows))
        assert exhaustive_optima(rows, 2 * n, check_rank=False) == (n + 1, (3 * n + 1) // 2)


if __name__ == "__main__":
    count = check_small()
    check_cycles()
    check_wider()
    print(f"Rank, optimum comparison and compression on {count:,} matrices")
    print("Unrestricted PH kernel and phase lifting checked on the same matrices and 83 wider or infeasible cases")
    print("Exact cycle optima verified at lengths 3 through 7")
