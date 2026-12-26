"""Synthetic binary observations on two linked loci and three labelled samples."""

from collections import defaultdict
from functools import cache
from itertools import combinations, product
from math import ceil, exp, fsum

FULL = 7
PAIRS = (3, 5, 6)
INITIAL = (tuple((i, 1 << i, 1 << i) for i in range(3)), (0, 0))


def settled(state):
    lineages, _ = state
    return len(lineages) == 1


@cache
def moves(state, crossing):
    lineages, mark = state
    if settled(state):
        return ()
    transitions = []
    for i, (population, left, right) in enumerate(lineages):
        if crossing and left and right:
            remaining = lineages[:i] + lineages[i + 1:]
            split = ((population, left, 0), (population, 0, right))
            transitions.append(((tuple(sorted(remaining + split)), mark), crossing))
    for (i, a), (j, b) in combinations(enumerate(lineages), 2):
        if a[0] != b[0]:
            continue
        remaining = lineages[:i] + lineages[i + 1:j] + lineages[j + 1:]
        merged = (a[0], a[1] | b[1], a[2] | b[2])
        tags = tuple(
            mark[locus - 1] or (merged[locus] if a[locus] and b[locus] else 0)
            for locus in (1, 2)
        )
        transitions.append(((tuple(sorted(remaining + (merged,))), tags), 1.0))
    return tuple(transitions)


def change_populations(distribution, populations):
    mapped = defaultdict(float)
    for (lineages, marks), probability in distribution.items():
        new = tuple(sorted((populations[p], left, right) for p, left, right in lineages))
        mapped[new, marks] += probability
    return dict(mapped)


def kill_rate(state, fourier, flip):
    return 2 * flip * sum(
        (mask & branch).bit_count() % 2
        for _, left, right in state[0]
        for mask, branch in zip(fourier, (left, right))
    )


def advance(distribution, duration, crossing, fourier, flip):
    # At most six chromosomes and at most three carrying both loci.
    bound = 15 + 3 * crossing + 12 * flip
    chunks = max(1, ceil(bound * duration / 8))
    mean = bound * duration / chunks
    for _ in range(chunks):
        weight = exp(-mean)
        powers = dict(distribution)
        result = defaultdict(float, {s: weight * p for s, p in powers.items()})
        for j in range(1, 61):
            next_powers = defaultdict(float)
            for state, probability in powers.items():
                events = moves(state, crossing)
                rate = kill_rate(state, fourier, flip)
                stay = 1 - (fsum(rate_ for _, rate_ in events) + rate) / bound
                next_powers[state] += probability * stay
                for destination, rate_ in events:
                    next_powers[destination] += probability * rate_ / bound
            powers = dict(next_powers)
            weight *= mean / j
            for state, probability in powers.items():
                result[state] += probability * weight
        distribution = dict(result)
    return distribution


def marked_coefficients(sister, youngest, oldest, crossing, flip, fourier):
    pair = tuple(i for i in range(3) if sister & (1 << i))
    merged_pops = tuple(pair[0] if i in pair else i for i in range(3))
    distribution = advance({INITIAL: 1.0}, youngest, crossing, fourier, flip)
    distribution = change_populations(distribution, merged_pops)
    distribution = advance(distribution, oldest - youngest, crossing, fourier, flip)
    distribution = change_populations(distribution, (0, 0, 0))
    answer = defaultdict(float)
    for _ in range(300):
        active = {}
        for state, probability in distribution.items():
            if settled(state):
                answer[state[1]] += probability
            else:
                active[state] = probability
        if fsum(active.values()) < 2e-13:
            return answer
        distribution = advance(active, 2, crossing, fourier, flip)
    raise RuntimeError("root truncation did not converge")


def probability_table(sister, crossing, flip=0.4):
    coefficients = {
        fourier: marked_coefficients(sister, 0.25, 0.9, crossing, flip, fourier)
        for fourier in product((0,) + PAIRS, repeat=2)
    }
    patterns = {}
    for raw in product(range(8), repeat=2):
        for mark in product(PAIRS, repeat=2):
            patterns[raw, mark] = fsum(
                (-1) ** sum((signal & mask).bit_count() for signal, mask in zip(raw, fourier))
                * coefficients[fourier].get(mark, 0.0)
                for fourier in coefficients
            ) / 64
    return patterns, coefficients


def main():
    absent, coeff_absent = probability_table(3, 0)
    linked, coeff_linked = probability_table(3, 0.7)
    assert all(abs(p) < 1e-12 for (_, (a, b)), p in absent.items() if a != b)
    assert min(linked.values()) > 0 and abs(fsum(linked.values()) - 1) < 1e-11
    for locus in (0, 1):
        for pair in PAIRS:
            prior = fsum(
                p for label, p in coeff_linked[0, 0].items() if label[locus] == pair
            )
            expected = exp(-0.65) / 3 + (1 - exp(-0.65) if pair == 3 else 0)
            assert abs(prior - expected) < 1e-11
    for pair in PAIRS:
        smallest = 0.25 if pair == 3 else 0.9
        assert abs(fsum(coeff_linked[pair, 0].values())
                   - exp(-1.6 * smallest) / 2.6) < 1e-11
    marginals = {pair: fsum(p for (a, _), p in coeff_absent[0, 0].items() if a == pair)
                 for pair in PAIRS}
    assert sum(marginals.values()) > 1 - 1e-11
    mismatch_if_independent = 1 - fsum(p * p for p in marginals.values())
    assert mismatch_if_independent > 0.5

    observed = (4, 4)
    candidate_weights = [
        fsum(prob for (raw, _), prob in table.items() if raw == observed)
        for table in (linked, probability_table(5, 0.7)[0], probability_table(6, 0.7)[0])
    ]
    posterior = [p / fsum(candidate_weights) for p in candidate_weights]
    assert posterior[0] > posterior[1] and abs(posterior[1] - posterior[2]) < 1e-12
    stay_same = fsum(p for (a, b), p in coeff_linked[0, 0].items() if a == b)
    assert 0 < stay_same < 1
    print("Joint posterior on the three species topologies:",
          ", ".join(f"{p:.7f}" for p in posterior))
    print(f"Linked probability of equal local topologies: {stay_same:.7f}")
    print(f"Independent-loci false disagreement at zero recombination: {mismatch_if_independent:.7f}")
    print("Synthetic mass, marginal topology, pair correlation and linkage checks passed.")


if __name__ == "__main__":
    main()
