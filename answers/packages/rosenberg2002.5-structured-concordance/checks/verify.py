"""Check the reduced structured-coalescent solver against independent calculations."""

from collections import defaultdict
from functools import cache
from itertools import combinations, product
import json
import math

import numpy as np
from scipy.linalg import expm

from concordance import Rates, first_inter_species_rule, monophyletic_rule, solve


def panmictic(d):
    return Rates(tuple((0.,) * d for _ in range(d)), (1.,) * d)


@cache
def pure_first(counts, desired):
    """First mixed event probability for a single undivided population."""
    total = sum(counts)
    if not total:
        return 0.
    i, j = desired
    rate = counts[i] * counts[j]
    for s, n in enumerate(counts):
        if n > 1:
            smaller = counts[:s] + (n - 1,) + counts[s + 1:]
            rate += math.comb(n, 2) * pure_first(smaller, desired)
    return rate / math.comb(total, 2)


def lineage_count(n, time):
    """Kingman lineage-count transition g_{ij}, independent of species labels."""
    q = np.zeros((n + 1, n + 1))
    for k in range(2, n + 1):
        q[k, k - 1] = math.comb(k, 2)
        q[k, k] = -q[k, k - 1]
    return expm(time * q)[n]


def old_three_species(samples, terminal_time, internal_time):
    """Independent Eq. (3)/(5) decomposition before the first interspecies event."""
    r, s, q = samples
    rates = np.zeros((r * s, r * s))
    states = list(product(range(1, r + 1), range(1, s + 1)))
    start = np.zeros(r * s)
    first, second = [lineage_count(n, terminal_time) for n in (r, s)]
    for i, (a, b) in enumerate(states):
        start[i] = first[a] * second[b]
        rates[i, i] = -math.comb(a + b, 2)
        if a > 1:
            rates[i, states.index((a - 1, b))] = math.comb(a, 2)
        if b > 1:
            rates[i, states.index((a, b - 1))] = math.comb(b, 2)
    survivors = start @ expm(internal_time * rates)
    # Species C has stayed in its own panmictic population for both epochs.
    third = lineage_count(q, terminal_time + internal_time)
    takahata = 1. - float(survivors.sum())
    answer = {(0, 1): takahata, (0, 2): 0., (1, 2): 0.}
    for (a, b), mass in zip(states, survivors):
        for c in range(1, q + 1):
            for pair in answer:
                answer[pair] += mass * third[c] * pure_first((a, b, c), pair)
    return takahata, answer


def literal_forward(sample_species, sample_demes, rates, time, remap):
    """Keep every sampled label and every merger for an independent small-case check."""
    start = tuple(sorted((1 << i, d) for i, d in enumerate(sample_demes))), ()
    states = [start]
    locations = {start: 0}
    transitions = []
    full_tip_set = (1 << len(sample_species)) - 1
    for state in states:
        forest, history = state
        changes = []
        if len(forest) > 1:
            for i, (bits, deme) in enumerate(forest):
                for target, m in enumerate(rates.migration[deme]):
                    if m:
                        moved = tuple(sorted((*forest[:i], *forest[i + 1:], (bits, target))))
                        changes.append(((moved, history), m))
            for i, j in combinations(range(len(forest)), 2):
                a, d = forest[i]
                b, e = forest[j]
                if d == e and rates.coalescence[d]:
                    after = [lineage for k, lineage in enumerate(forest) if k not in (i, j)]
                    merged = a | b
                    after.append((merged, d))
                    changes.append(((tuple(sorted(after)), history + (merged,)), rates.coalescence[d]))
        transitions.append(changes)
        for dest, _ in changes:
            if dest not in locations:
                locations[dest] = len(states)
                states.append(dest)
    q = np.zeros((len(states), len(states)))
    for i, changes in enumerate(transitions):
        for dest, rate in changes:
            q[i, locations[dest]] += rate
            q[i, i] -= rate
    distribution = expm(time * q)[0]
    early, final, mono = defaultdict(float), defaultdict(float), 0.
    by_species = {
        color: sum(1 << s for s, color_s in enumerate(sample_species) if color == color_s)
        for color in set(sample_species)
    }

    def colors(bits):
        return tuple(sorted({c for i, c in enumerate(sample_species) if bits & (1 << i)}))

    def inspect(history):
        pair = next((colors(bits) for bits in history if len(colors(bits)) > 1), None)
        accepted = pair == (0, 1) and all(
            bits in history or bits.bit_count() == 1 for bits in by_species.values()
        )
        return pair, accepted

    def finish(forest, history, probability):
        nonlocal mono
        if len(forest) == 1:
            assert forest[0] == full_tip_set
            pair, accepted = inspect(history)
            final[pair] += probability
            mono += probability * accepted
            return
        weight = probability / math.comb(len(forest), 2)
        for i, j in combinations(range(len(forest)), 2):
            merged = forest[i] | forest[j]
            finish(tuple(x for k, x in enumerate(forest) if k not in (i, j)) + (merged,),
                   history + (merged,), weight)

    # Both demes map to the same common ancestral deme. Hence the root's
    # next pair is uniformly selected and the literal process is finite.
    assert remap == ((1.,), (1.,))
    for (forest, history), p in zip(states, distribution):
        pair, _ = inspect(history)
        if pair is not None:
            early[pair] += p
        finish(tuple(bits for bits, _ in forest), history, p)
    return early, final, mono, len(states)


def main():
    plain = first_inter_species_rule()
    mono = monophyletic_rule(((0, 1), 2), 3)
    root = panmictic(1)
    merge = ((1.,), (1.,))
    t = .63
    three = [[[1, 1, 0], [0, 0, 1]], plain, [(t, panmictic(2), merge)], root]
    early, final = solve(*three)
    expected = float(1. - (2 / 3) * np.exp(-t))
    np.testing.assert_allclose(final[(0, 1)], expected, atol=1e-13)
    np.testing.assert_allclose(early[(0, 1)], 1. - np.exp(-t), atol=1e-13)

    counts = (3, 2, 4)
    first_time, second_time = .31, .79
    split = ((1., 0.), (1., 0.), (0., 1.))
    collapse_then_merge = [(first_time, panmictic(3), split), (second_time, panmictic(2), merge)]
    start = np.diag(counts)
    early, final = solve(start, plain, collapse_then_merge, root)
    old_t, old_concordance = old_three_species(counts, first_time, second_time)
    np.testing.assert_allclose(early[(0, 1)], old_t, atol=1e-13)
    np.testing.assert_allclose(list(final.values()), list(old_concordance.values()), atol=1e-13)

    rates = Rates(((0., .37), (.94, 0.)), (.7, 1.5))
    sample = ((1, 1, 0), (1, 0, 1))
    migration = [(t, rates, merge)]
    early, final = solve(sample, plain, migration, root)
    _, monophyletic = solve(sample, mono, migration, root)
    direct_early, direct_final, direct_mono, literal_count = literal_forward(
        (0, 0, 1, 2), (0, 1, 0, 1), rates, t, merge,
    )
    np.testing.assert_allclose(list(early.values()), [direct_early[i] for i in early], atol=1e-13)
    np.testing.assert_allclose(list(final.values()), [direct_final[i] for i in final], atol=1e-13)
    np.testing.assert_allclose(monophyletic["success"], direct_mono, atol=1e-13)
    assert monophyletic["success"] < final[(0, 1)]

    stochastic = ((.29, .71), (.43, .57))
    stochastic_answer = solve(sample, plain, [(0., rates, stochastic)], rates)[1]
    direct = defaultdict(float)
    for dests in product(range(2), repeat=4):
        initial = np.zeros((2, 3), dtype=int)
        weight = 1.
        for species, start_deme, end_deme in zip((0, 0, 1, 2), (0, 1, 0, 1), dests):
            weight *= stochastic[start_deme][end_deme]
            initial[end_deme, species] += 1
        for key, p in solve(initial, plain, [], rates)[1].items():
            direct[key] += p * weight
    np.testing.assert_allclose(list(stochastic_answer.values()), [direct[i] for i in stochastic_answer], atol=1e-13)

    for topology, value in ((((0, 1), (2, 3)), 2 / 18), ((((0, 1), 2), 3), 1 / 18)):
        result = solve([[1, 1, 1, 1]], monophyletic_rule(topology, 4), [], root)[1]
        np.testing.assert_allclose(result["success"], value, atol=1e-13)

    larger = ((4, 1, 3), (1, 4, 2))
    large_early, large_final = solve(larger, plain, migration, root)
    _, large_mono = solve(larger, mono, migration, root)
    np.testing.assert_allclose(sum(large_final.values()), 1., atol=1e-12)
    np.testing.assert_allclose(sum(large_mono.values()), 1., atol=1e-12)

    print(json.dumps({
        "single_copy_panmictic_theory": expected,
        "nine_sample_topological_probability": old_concordance[(0, 1)],
        "nine_sample_takahata_probability": old_t,
        "structured_literal_comparison": {
            "labeled_states": literal_count,
            "takahata": early[(0, 1)],
            "topological": final[(0, 1)],
            "monophyletic": monophyletic["success"],
        },
        "fifteen_copy_structured": {
            "topological": large_final[(0, 1)],
            "takahata": large_early[(0, 1)],
            "monophyletic": large_mono["success"],
        }
    }, indent=2))


if __name__ == "__main__":
    main()
