#!/usr/bin/env python3
"""Independent exact checks.  These do not compile or kernel-check Lean."""

from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

from algorithm import (
    all_minors, classify_two_ultrametrics, higher_rank_witness, is_ultrametric,
    line_minor_table, max_assignment, satisfies_circuits, taxon_triangles, two_max,
)


def brute_assignment(matrix, columns):
    return max(sum(matrix[i][p[i]] for i in range(len(matrix))) for p in permutations(columns))


def minor_criterion(u, v, n):
    q = line_minor_table(u, v)
    return all(len({q[frozenset(pair)] for pair in combinations(T, 2)}) == 1
               for T in taxon_triangles(n))


def check_assignment():
    rng, count = Random(81019), 0
    for r in range(1, 6):
        for _ in range(16):
            A = [[Fraction(rng.randrange(-20, 21), rng.randrange(1, 5))
                  for _ in range(r + 2)] for _ in range(r)]
            for cols in combinations(range(r + 2), r):
                assert max_assignment(A, cols) == brute_assignment(A, cols)
                count += 1
    return count


def check_two_rows():
    local_pairs = taxon_pairs = failed_lines = 0
    triples = [p for p in product(range(-2, 3), repeat=3) if two_max(p)]
    for u, v in product(triples, repeat=2):
        answer = classify_two_ultrametrics(u, v, 3)
        assert answer["contained"] == minor_criterion(u, v, 3)
        if not answer["contained"]:
            x = answer["point"]
            assert all(t > 0 for t in x)
            assert satisfies_circuits(x, line_minor_table(u, v), 2)
            assert not is_ultrametric(x, 3)
            failed_lines += 1
        local_pairs += 1
    # All binary-valued ultrametrics on four taxa, including multifurcations.
    U = [p for p in product((0, 1), repeat=6) if is_ultrametric(p, 4)]
    for u, v in product(U, repeat=2):
        answer = classify_two_ultrametrics(u, v, 4)
        assert answer["contained"] == minor_criterion(u, v, 4)
        if not answer["contained"]:
            x = answer["point"]
            assert satisfies_circuits(x, line_minor_table(u, v), 2)
            assert not is_ultrametric(x, 4)
        taxon_pairs += 1
    # Oppositely ordered caterpillars give valid nontrivial lines at every n.
    for n in range(3, 13):
        edges = list(combinations(range(n), 2))
        u = [max(i, j) for i, j in edges]
        v = [max(n - 1 - i, n - 1 - j) for i, j in edges]
        assert classify_two_ultrametrics(u, v, n)["contained"]
    # The four-taxon crossed balanced pair also passes; not only caterpillars.
    assert classify_two_ultrametrics([0, 1, 1, 1, 1, 0], [1, 0, 1, 1, 0, 1], 4)["contained"]
    return local_pairs, taxon_pairs, failed_lines


def check_higher_rank():
    rng, count, circuit_count = Random(271828), 0, 0
    for e in range(3, 9):
        for r in range(3, e + 1):
            for _ in range(4):
                A = [[Fraction(rng.randrange(-7, 8), rng.randrange(1, 4))
                      for _ in range(e)] for _ in range(r)]
                q = all_minors(A)
                result = higher_rank_witness(A, (0, 1, 2))
                x = result["point"]
                assert all(t > 0 for t in x)
                assert x[0] == x[1] == 1 and x[2] >= 2
                assert not two_max(x[i] for i in (0, 1, 2))
                assert satisfies_circuits(x, q, r)
                circuit_count += len(list(combinations(range(e), r + 1)))
                count += 1
    # Input rows themselves can be ultrametric; the obstruction still applies.
    for r in (3, 4, 5, 6):
        A = [[Fraction(i)] * 6 for i in range(r)]  # Star-tree samples.
        result = higher_rank_witness(A, next(taxon_triangles(4)))
        assert all(is_ultrametric(row, 4) for row in A)
        assert satisfies_circuits(result["point"], all_minors(A), r)
        assert not is_ultrametric(result["point"], 4)
        count += 1
    return count, circuit_count


def main():
    assignments = check_assignment()
    local_pairs, taxon_pairs, failures = check_two_rows()
    witnesses, circuits = check_higher_rank()
    print(f"PASS: {assignments} assignment minors agree with exhaustive permutations")
    print(f"PASS: {local_pairs} three-taxon pairs and {taxon_pairs} four-taxon pairs")
    print(f"PASS: {failures} local noncontainment certificates satisfy all line circuits")
    print(f"PASS: {witnesses} positive higher-rank witnesses; {circuits} circuit checks")
    print("PASS: arbitrary-size opposite caterpillar examples through 12 taxa")
    print("Lean compilation and Palomar comparator were not run.")


if __name__ == "__main__":
    main()
