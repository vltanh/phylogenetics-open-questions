"""Small exact PH optima and feasibility from literal haplotype pairs."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product

from solver import group_matrix, largest_clique, matchings, round_certificate
from verify import phi, uniform_certificate


def literal_rows(haplotypes):
    return {tuple(a if a == b else 2 for a, b in zip(first, second))
            for first, second in combinations_with_replacement(sorted(haplotypes), 2)}


def optimum(rows, width):
    candidates = tuple(product((0, 1), repeat=width))
    for size in range(len(candidates) + 1):
        if any(rows <= literal_rows(haps) for haps in combinations(candidates, size)):
            return size
    raise AssertionError("the full binary cube explains every genotype")


def check_instance(rows, width, expected_optimum=None):
    rows = set(rows)
    opt = optimum(rows, width)
    if expected_optimum is not None:
        assert opt == expected_optimum
    inst = matchings(rows)
    x, y = uniform_certificate(inst)
    n = sum(2 in row for row in rows)
    t = len(rows) - n
    ell = max((sum(row[j] == 2 for row in rows) for j in range(width)), default=0)
    k = max((row.count(2) for row in rows), default=1)
    m = 2**max(k - 1, 0)
    density = F(ell * (ell + 3), 2 * (ell + 1))
    for scale in (F(1), F(3, 2), F(2), F(m)):
        haps = round_certificate(inst, x, y, scale)
        assert rows <= literal_rows(haps)
        assert opt <= len(haps) <= t + scale * (sum(x) - t) + n * phi(m, scale)
        if expected_optimum == sum(x):
            assert len(haps) <= (scale + density * phi(m, scale)) * opt
    for size in (1, 2, 3, 5):
        ratio = (1 + F(1, size)) * density + sum(F(1, s) for s in range(2, size + 1)) / 2
        for bound in (None, ell):
            haps = group_matrix(rows, size, bound)
            assert rows <= literal_rows(haps)
            assert opt <= len(haps) <= t + ratio * opt


def main():
    faces = {tuple(allele if j == axis else 2 for j in range(3))
             for axis in range(3) for allele in (0, 1)}
    # Each face imposes incident LP mass at least two, and each vertex is on three faces.
    # The uniform half-weight assignment attains that lower bound of four.
    check_instance(faces, 3, 4)
    check_instance(faces | {(0, 0, 0)}, 3, 4)
    for width in (0, 1, 2):
        all_rows = tuple(product((0, 1, 2), repeat=width))
        for size in range(len(all_rows) + 1):
            for rows in combinations(all_rows, size):
                check_instance(rows, width)
    assert matchings([(2,), (2,)]) == matchings([(2,)])
    assert group_matrix([(2,), (2,)], 2, 1) == {(0,), (1,)}
    bad_calls = (
        lambda: matchings([(0,), (0, 0)]),
        lambda: matchings([(3,)]),
        lambda: matchings([(2.0,)]),
        lambda: largest_clique([(2,), (0,)], 0),
        lambda: group_matrix([(2,)], 1, 0),
        lambda: group_matrix([(2,)], 1.5),
    )
    for call in bad_calls:
        try:
            call()
        except ValueError:
            continue
        raise AssertionError("invalid matrix or bound accepted")
    print("Literal pair oracle verified exact optima, feasible outputs, and approximation budgets.")


if __name__ == "__main__":
    main()
