"""Exact rational verification of the shared-motif scanner and sensitivity example."""

from fractions import Fraction as F
from itertools import product
from math import prod


def probability_vectors(word, panel, prior):
    """Return local placement weights, their separate normalization, and posteriors."""
    weights = []
    for offsets, prototype in panel:
        # None is an optional absent-placement value.
        starts = [None, *range(len(word) - max(offsets))]
        local = []
        for start in starts:
            likelihood_ratio = F(1)
            if start is not None:
                for offset, symbol in zip(offsets, prototype):
                    copied = word[start + offset] == symbol
                    likelihood_ratio *= F(3, 2) if copied else F(1, 2)
            local.append(likelihood_ratio * F(1, len(starts)) * F(1, 2 ** len(word)))
        weights.append(local)
    marginal = sum(p * sum(row) for p, row in zip(prior, weights))
    posterior = [
        [p * weight / marginal for weight in row]
        for p, row in zip(prior, weights)
    ]
    return weights, marginal, posterior


def contraction(prior, posteriors, support):
    return sum(
        prod(q[u] for q in posteriors) / prior[u] ** (len(posteriors) - 1)
        for u in support
    )


def check_scanner():
    panel = [((0, 2), "AB"), ((0,), "B"), ((0, 1), "AA")]
    prior = [F(1, 4), F(1, 2), F(1, 4)]
    labels = range(len(prior))
    words = ["".join(word) for word in product("AB", repeat=3)]
    records = {word: probability_vectors(word, panel, prior) for word in words}
    assert sum(record[1] for record in records.values()) == 1
    for u in labels:
        assert sum(sum(record[0][u]) for record in records.values()) == 1

    total_null = total_alt = F(0)
    for texts in product(words, repeat=3):
        weights, marginals, placement = zip(*(records[word] for word in texts))
        posteriors = [[sum(row) for row in local] for local in placement]
        null = prod(marginals)
        alt = sum(prior[u] * prod(sum(w[u]) for w in weights) for u in labels)
        total_null += null
        total_alt += alt
        lr = contraction(prior, posteriors, labels)
        assert lr == alt / null
        assert all(sum(q) == 1 for q in posteriors)

        for u in labels:
            direct_mode = F(0)
            for starts in product(*(range(len(w[u])) for w in weights)):
                joint = prior[u] * prod(w[u][j] for w, j in zip(weights, starts)) / alt
                transformed = prod(q[u][j] for q, j in zip(placement, starts))
                transformed /= lr * prior[u] ** (len(texts) - 1)
                assert joint == transformed
                direct_mode = max(direct_mode, joint)
            factored_mode = prod(max(q[u]) for q in placement)
            factored_mode /= lr * prior[u] ** (len(texts) - 1)
            assert direct_mode == factored_mode

        kept = [{0, 1}, {1, 2}, {0, 1}]
        approximate = contraction(prior, posteriors, set.intersection(*kept))
        omitted = [sum(q[u] for u in labels if u not in seen) for q, seen in zip(posteriors, kept)]
        maxima = [max(q[u] / prior[u] for u in labels) for q in posteriors]
        certificate = sum(eps * prod(maxima[h] for h in range(3) if h != s)
                          for s, eps in enumerate(omitted))
        assert 0 <= lr - approximate <= certificate
    assert total_null == total_alt == 1


def placed_mass(prototype, word):
    motif = sum(F(3, 4) if symbol == prototype else F(1, 4) for symbol in word)
    return motif / 4


def example_laws():
    words = ["".join(word) for word in product("AB", repeat=2)]
    null = {}
    alt = {}
    for common in "AB":
        prior = {u: F(3, 4) if u == common else F(1, 4) for u in "AB"}
        for x, y in product(words, repeat=2):
            joint = sum(prior[u] * placed_mass(u, x) * placed_mass(u, y) for u in "AB")
            independent = prod(sum(prior[u] * placed_mass(u, w) for u in "AB") for w in (x, y))
            # Equal context probabilities under H0 and H1.
            alt[common, x, y] = joint / 2
            null[common, x, y] = independent / 2
    return null, alt


def optimum_at_size(null, alt, budget):
    power = F(0)
    for outcome in sorted(null, key=lambda x: alt[x] / null[x], reverse=True):
        spent = min(budget, null[outcome])
        power += spent * alt[outcome] / null[outcome]
        budget -= spent
    return power


def check_sensitivity():
    null, alt = example_laws()
    assert sum(null.values()) == sum(alt.values()) == 1
    marginals = [{words: sum(law[c, *words] for c in "AB")
                  for words in {key[1:] for key in law}} for law in (null, alt)]
    marginal_null, marginal_alt = marginals
    budget = F(9, 256)
    cutoff = F(6, 5)
    rejection = [state for state in null if alt[state] / null[state] > cutoff]
    assert set(rejection) == {("A", "BB", "BB"), ("B", "AA", "AA")}
    assert sum(null[state] for state in rejection) == budget
    assert sum(alt[state] for state in rejection) == F(12, 256)
    assert optimum_at_size(null, alt, budget) == F(12, 256)
    assert optimum_at_size(marginal_null, marginal_alt, budget) == F(45, 1088)
    assert F(12, 256) - F(45, 1088) == F(3, 544)


if __name__ == "__main__":
    check_scanner()
    check_sensitivity()
    print("Exact sparse-window, placement, posterior, and fixed-size sensitivity checks passed.")
