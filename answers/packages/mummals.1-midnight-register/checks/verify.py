"""Independent finite enumerations of the register and refresh-channel claims."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, sqrt

from model import (best_posterior_recall, binomial_upper_tail, capacity_ratio,
                   conditional_weights, emit_distribution, lengths, likelihood,
                   moment, reference_pairs,
                   true_pair_identity_probability)


def all_inputs(sizes, alphabet):
    return product(*(tuple(product(range(alphabet), repeat=n)) for n in sizes))


def pair_matchings(a, b):
    for size in range(min(a, b) + 1):
        for i in combinations(range(a), size):
            for j in combinations(range(b), size):
                yield set(zip(i, j))


def exact_pair_bayes():
    outputs = 0
    examples = 0
    for m, k, retain in product(range(1, 4), (2, 3), (F(0), F(1, 2), F(3, 4))):
        sizes = lengths(2, m, k)
        alternatives = [reference_pairs(2, m, j)[0, 1] for j in range(k)]
        predictions = tuple(pair_matchings(*sizes))
        expected = observation_mass = null_moment = joint_tv = F(0)
        marginal_match = F(0)
        null_mass = F(1, 2 ** sum(sizes))
        for strings in all_inputs(sizes, 2):
            probabilities = [likelihood(strings, m, j, 2, retain) for j in range(k)]
            for j, probability in enumerate(probabilities):
                matches = sum(strings[0][t] == strings[1][t + j] for t in range(m))
                assert probability / null_mass == (1 + retain ** 2) ** matches * (
                    1 - retain ** 2) ** (m - matches)
            mixture = sum(probabilities) / k
            observation_mass += mixture
            null_moment += (probabilities[0] / null_mass) ** 2 * null_mass
            joint_tv += sum(abs(px - null_mass) for px in probabilities) / (2 * k)
            marginal_match += probabilities[0] * (strings[0][0] == strings[1][0])
            if not mixture:
                continue
            posterior = conditional_weights(strings, m, k, 2, retain)
            weights = [tuple(len(P & R) for R in alternatives) for P in predictions]
            brute = max(sum(p * n for p, n in zip(posterior, overlaps)) for overlaps in weights) / m
            assert brute == max(posterior) == best_posterior_recall(strings, m, posterior)
            expected += mixture * brute
            outputs += 1
        assert observation_mass == 1
        assert marginal_match == true_pair_identity_probability(2, retain)
        assert null_moment == moment(2, 2, retain) ** m
        assert 4 * joint_tv ** 2 <= null_moment - 1
        assert expected <= F(1, k) + joint_tv
        assert retain != 0 or expected == F(1, k)
        examples += 1
    print(f"{examples} two-row Bayes experiments and {outputs} conditional exhaustive optima")


def reference_checks():
    cases = packed = 0
    for rows, core, registers in product(range(2, 7), (1, 2, 5, 12), range(2, 8)):
        refs = [reference_pairs(rows, core, j) for j in range(registers)]
        for pair in refs[0]:
            assert len(set.union(*(R[pair] for R in refs))) == core * registers
            packed += 1
        # Reconstruct each reference as globally ordered columns with unused residues as singletons.
        for j, R in enumerate(refs):
            before = [(r, x) for r in range(rows) for x in range(r * j)]
            after = [(r, x) for r, n in enumerate(lengths(rows, core, registers))
                     for x in range(r * j + core, n)]
            columns = [[item] for item in before]
            columns.extend([(r, r * j + a) for r in range(rows)] for a in range(core))
            columns.extend([item] for item in after)
            for r, n in enumerate(lengths(rows, core, registers)):
                assert [x for col in columns for s, x in col if s == r] == list(range(n))
            for pair, pairs in R.items():
                actual = {(a[1], b[1]) for col in columns for a, b in combinations(col, 2)
                          if (a[0], b[0]) == pair}
                assert actual == pairs
        closed = 1 + F((rows - 2) * (registers - 1), 3 * core)
        assert capacity_ratio(rows, core, registers) == closed
        cases += 1
    print(f"{cases} consistent reference families and {packed} pair-support packings")


def refresh_moments():
    cases = 0
    for alphabet, rows, retain in product((2, 3, 4), (2, 3, 4), (F(0), F(1, 5), F(3, 5), F(1))):
        null = F(1, alphabet ** rows)
        probabilities = []
        for observed in product(range(alphabet), repeat=rows):
            # Literal enumeration of all retention subsets and latent states.
            actual = F(0)
            for mask in product((False, True), repeat=rows):
                num = sum(mask)
                weight = retain ** num * ((1 - retain) / alphabet) ** (rows - num)
                count = sum(all(not keep or letter == latent for letter, keep in zip(observed, mask))
                            for latent in range(alphabet))
                actual += F(count, alphabet) * weight
            assert actual == emit_distribution(observed, alphabet, retain)
            probabilities.append(actual)
        assert sum(probabilities) == 1
        assert sum(probability ** 2 / null for probability in probabilities) == moment(
            alphabet, rows, retain)
        cases += 1
    print(f"{cases} column laws and likelihood second moments checked by latent-state enumeration")


def multiple_bayes():
    prob = F(0)
    sizes = lengths(3, 1, 3)
    for strings in all_inputs(sizes, 2):
        likelihoods = [likelihood(strings, 1, j, 2, F(1, 2)) for j in range(3)]
        post = conditional_weights(strings, 1, 3, 2, F(1, 2))
        score = best_posterior_recall(strings, 1, post)
        prob += sum(likelihoods, F(0)) / 3
        assert max(post) <= score <= min(1, capacity_ratio(3, 1, 3) * max(post))
    assert prob == 1
    print("Three-row posterior envelope checked on all 512 observations")


def twenty_letter_instance():
    rows, core, registers, retain = 3, 200, 8, F(1, 25)
    rho_collision = true_pair_identity_probability(20, retain)
    assert rho_collision == F(644, 12500)
    cutoff = (3 * core + 19) // 20
    bad = comb(rows, 2) * binomial_upper_tail(core, rho_collision, cutoff)
    moment_excess = moment(20, rows, retain) ** core - 1
    gap = F(9, 100)
    assert moment_excess < 4 * gap ** 2
    assert bad < F(1, 10000)
    conditioned = (capacity_ratio(rows, core, registers) / registers + gap) / (1 - bad)
    assert conditioned < F(217, 1000)
    print(f"Positive-signal 20-letter instance: deviation {sqrt(float(moment_excess))/2:.5f}, "
          f"bad-identity mass <= {float(bad):.7f}, conditional Q < {float(conditioned):.5f}")


if __name__ == "__main__":
    reference_checks()
    refresh_moments()
    exact_pair_bayes()
    multiple_bayes()
    twenty_letter_instance()
