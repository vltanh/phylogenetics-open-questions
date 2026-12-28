"""Analytic cases and an independent finite-site simulation."""

from itertools import product
from math import exp, sqrt

import numpy as np

from covariance import Epoch, Model, corrected_delta, covariance_entry, decompose, pair_mean


def check_two_taxa():
    for t, ra, rb, r, c in product((0., 0.6, 3.), (0., 0.3), (0., 1.7), (.2, 1.3), (.9, 2.)):
        model = Model(2, (Epoch(t, (0, 1), (0., 0.), (ra, rb)),), c, r)
        x = exp(-t * (ra + rb)) * c / (c + 2 * r)
        y = exp(-2 * t * (ra + rb)) * c / (c + 4 * r)
        p = .75 * (1 - x)
        coal, sub = covariance_entry(model, (0, 1), (1, 0))
        np.testing.assert_allclose(pair_mean(model, (1, 0)), p, atol=2e-14)
        np.testing.assert_allclose(coal, 9. * (y - x*x) / 16., atol=2e-14)
        np.testing.assert_allclose(sub, p * (1-p) - coal, atol=2e-14)


def leaf_alphabet_probabilities(total_decay):
    signal = np.exp(-np.asarray(total_decay))
    return np.stack((.25 + .75 * signal, .25 * (1-signal),
                     .25 * (1-signal), .25 * (1-signal)), axis=-1)


def check_independent_terminal_mutations():
    ra, rb, rc, rd = (.8, 0., 1.2, 2.1)
    model = Model(4, (Epoch(1., (0, 1, 2, 3), (0.,)*4, (ra, rb, rc, rd)),), 1., 0.)
    pairs, means, coal, sub = decompose(model)
    np.testing.assert_allclose(coal, 0., atol=2e-14)
    probs = leaf_alphabet_probabilities((ra, rb, rc, rd))
    values = np.array([[int(site[i] != site[j]) for i, j in pairs]
                       for site in product(range(4), repeat=4)])
    weights = np.array([np.prod(probs[np.arange(4), site])
                        for site in product(range(4), repeat=4)])
    first = weights @ values
    np.testing.assert_allclose(means, first, atol=2e-14)
    center = values - first
    np.testing.assert_allclose(sub, (center.T * weights) @ center, atol=2e-14)


def sample_history(model, rng):
    current = {i: (i, 0.) for i in range(model.taxa)}
    children = {}
    next_node = model.taxa
    intervals = model.epochs + (
        Epoch(float("inf"), (0,) * model.taxa,
              (model.root_coalescence,), (model.root_decay,)),
    )
    for epoch in intervals:
        remaining = epoch.duration
        while len(current) > 1:
            active = list(current)
            candidates = [(a, b, epoch.coalescence[epoch.population[current[a][0]]])
                          for i, a in enumerate(active) for b in active[i+1:]
                          if epoch.population[current[a][0]] == epoch.population[current[b][0]]]
            rate = sum(x[2] for x in candidates)
            wait = rng.exponential(1. / rate) if rate else float("inf")
            for node, (leaf, length) in current.items():
                current[node] = (leaf, length + epoch.decay[epoch.population[leaf]] * min(wait, remaining))
            if wait >= remaining:
                break
            remaining -= wait
            threshold = rng.random() * rate
            for a, b, pair_rate in candidates:
                threshold -= pair_rate
                if threshold < 0:
                    break
            representative, length_a = current.pop(a)
            _, length_b = current.pop(b)
            children[next_node] = ((a, length_a), (b, length_b))
            current[next_node] = (representative, 0.)
            next_node += 1
        if len(current) == 1:
            break
    return current.popitem()[0], children


def sample_three_sites(model, rng, count):
    pairs = [(0, 1), (0, 2), (2, 3)]
    accum = np.empty((count, 3, len(pairs)))
    for g in range(count):
        root, children = sample_history(model, rng)
        # A common root nucleotide of zero can be fixed independently for each JC site,
        # since simultaneous translation of all nucleotides preserves mismatches.
        bases = {root: np.zeros(3, dtype=int)}
        for node in range(root, model.taxa - 1, -1):
            for child, length in children[node]:
                event = np.searchsorted(np.cumsum(leaf_alphabet_probabilities(length)), rng.random(3))
                bases[child] = bases[node] ^ event
        accum[g] = np.stack([bases[a] != bases[b] for a, b in pairs], axis=-1)
    return pairs, accum


def check_independent_gene_and_site_simulation():
    model = Model(4, (
        Epoch(.3, (0, 1, 2, 3), (.1,)*4, (.8, 0., 1.2, 2.1)),
        Epoch(.35, (0, 0, 1, 1), (.6, 2.1), (1.4, .2)),
        Epoch(.25, (0, 0, 0, 0), (1.3,), (.5,)),
    ), 1.5, .7)
    count = 20000
    pairs, data = sample_three_sites(model, np.random.default_rng(1), count)
    means = [pair_mean(model, pair) for pair in pairs]
    center = data - means

    def check(empirical, expected):
        assert abs(empirical.mean() - expected) <= 5 * empirical.std(ddof=1) / sqrt(count) + 1e-12

    for i, first in enumerate(pairs):
        check(data[:, :, i].mean(axis=1), means[i])
        for j, second in enumerate(pairs):
            c, s = covariance_entry(model, first, second)
            same = center[:, :, i] * center[:, :, j]
            across = center[:, :, i] * center[:, (1, 2, 0), j]
            check(across.mean(axis=1), c)
            check((same - across).mean(axis=1), s)
    decomp_pairs, means, coal, sub = decompose(model)
    assert min(np.linalg.eigvalsh(coal)) > -1e-12
    assert min(np.linalg.eigvalsh(sub)) > -1e-12
    distance, covariance = corrected_delta(means, coal, sub, 100, 3)
    assert np.isfinite(distance).all() and np.isfinite(covariance).all()
    index = {pair: k for k, pair in enumerate(decomp_pairs)}
    ab_cd = distance[index[(0, 1)]] + distance[index[(2, 3)]]
    ac_bd = distance[index[(0, 2)]] + distance[index[(1, 3)]]
    ad_bc = distance[index[(0, 3)]] + distance[index[(1, 2)]]
    assert ab_cd < ac_bd
    np.testing.assert_allclose(ac_bd, ad_bc, atol=2e-14)


if __name__ == "__main__":
    check_two_taxa()
    check_independent_terminal_mutations()
    check_independent_gene_and_site_simulation()
    print("48 two-taxon analytic cases, 256 enumerated terminal patterns,")
    print("and 20,000 simulated genealogies with three JC sites each passed.")
