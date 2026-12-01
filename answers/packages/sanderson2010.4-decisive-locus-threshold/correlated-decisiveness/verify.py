"""Exact checks for the two-quality model. Uses the Python standard library."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, perm, prod


TAXA = 5
LOCI = 4
P = (Fraction(1, 3), Fraction(2, 3))
RHO = Fraction(1, 2)


def group_mask(taxa):
    return sum(1 << taxon for taxon in taxa)


def locus_data():
    taxa = range(TAXA)
    triples = [group_mask(group) for group in combinations(taxa, 3)]
    cuts = [
        [group_mask(pair)] + [1 << taxon for taxon in taxa if taxon not in pair]
        for pair in combinations(taxa, 2)
    ]
    rows = []
    for locus in range(1 << TAXA):
        covered = group_mask(i for i, triple in enumerate(triples) if locus & triple == triple)
        crossed = group_mask(i for i, groups in enumerate(cuts) if all(locus & g for g in groups))
        size = locus.bit_count()
        # For one specified row, each probability has denominator 3**TAXA.
        rows.append((covered, crossed, 2 ** (TAXA - size), 2**size))
    return rows, len(triples), len(cuts)


def enumerate_matrices():
    """Sum Markov-model weights over all 32**4 ordered coverage matrices."""
    rows, ntriples, ncuts = locus_data()
    all_cuts = (1 << ncuts) - 1
    total = decisive = deficits_one = deficits_two = matrices = 0

    def extend(depth, low, high, seen, seen_twice, cuts):
        nonlocal total, decisive, deficits_one, deficits_two, matrices
        if depth == LOCI:
            matrices += 1
            weight = low + high
            total += weight
            decisive += weight * (cuts == all_cuts)
            deficits_one += weight * (ntriples - seen.bit_count())
            deficits_two += weight * (ntriples - seen_twice.bit_count())
            return
        if depth:
            # Transition numerators, with denominator 4.
            low, high = 3 * low + high, low + 3 * high
        for triples, crossed, emit_low, emit_high in rows:
            extend(depth + 1, low * emit_low, high * emit_high,
                   seen | triples, seen_twice | (seen & triples), cuts | crossed)

    extend(0, 1, 1, 0, 0, 0)
    assert matrices == 2 ** (TAXA * LOCI)
    assert total == 2 * 3 ** (TAXA * LOCI) * 4 ** (LOCI - 1)
    return tuple(Fraction(value, total) for value in (decisive, deficits_one, deficits_two))


def path_probability(states):
    stay = (1 + RHO) / 2
    return Fraction(1, 2) * prod(stay if a == b else 1 - stay
                                 for a, b in zip(states, states[1:]))


def conditional_formulas():
    """Average independent closed forms over all 16 quality paths."""
    success = one = two = Fraction(0)
    for states in product(range(2), repeat=LOCI):
        path = path_probability(states)
        qualities = [P[s] for s in states]
        any_full = 1 - prod(1 - p**5 for p in qualities)
        # Without a full row, each pair of taxa must meet the set of
        # omissions by size-four rows. Four loci then need distinct omissions.
        distinct_omissions = perm(TAXA, LOCI) * prod(p**4 * (1 - p) for p in qualities)
        success += path * (any_full + distinct_omissions)
        no_hit = prod(1 - p**3 for p in qualities)
        odds = [p**3 / (1 - p**3) for p in qualities]
        one += path * comb(TAXA, 3) * no_hit
        two += path * comb(TAXA, 3) * no_hit * (1 + sum(odds))
    return success, one, two


def check_variance():
    for m in range(1, 10):
        # Var(sum of stationary +/-1 states) scales to Var(A_m)
        # by multiplying by the squared half-difference of the hazards.
        second_moment = sum(path_probability(s) * (2 * sum(s) - m) ** 2
                            for s in product(range(2), repeat=m))
        covariance_sum = m + 2 * sum((m - lag) * RHO**lag for lag in range(1, m))
        assert second_moment == covariance_sum


def check_nested_panels():
    """Check complete-panel equivalence and its probability at three horizons."""
    rows, _, ncuts = locus_data()
    all_cuts = (1 << ncuts) - 1
    weights = (1, 2, 2)
    success = [0] * len(weights)
    for arrivals in product(range(len(weights)), repeat=TAXA):
        path_weight = prod(weights[t] for t in arrivals)
        crossed = 0
        for m in range(len(weights)):
            panel = group_mask(x for x, t in enumerate(arrivals) if t <= m)
            crossed |= rows[panel][1]
            assert (crossed == all_cuts) == (max(arrivals) <= m)
            if crossed == all_cuts:
                success[m] += path_weight
    for m, weight in enumerate(success):
        assert Fraction(weight, sum(weights) ** TAXA) == (
            Fraction(sum(weights[:m + 1]), sum(weights)) ** TAXA
        )


if __name__ == "__main__":
    matrix_values = enumerate_matrices()
    assert matrix_values == conditional_formulas()
    check_variance()
    check_nested_panels()
    success, one, two = matrix_values
    print(f"All {2 ** (TAXA * LOCI):,} coverage matrices agree with the quality-path formulas.")
    print(f"Decisiveness probability = {success}")
    print(f"Expected number of triples with zero hits = {one}")
    print(f"Expected number of triples with at most one hit = {two}")
    print("Markov covariance sums agree with exact path enumeration through nine loci.")
    print("All 243 five-taxon discovery histories satisfy the nested-panel law at three horizons.")
