"""Finite inputs and numerical evaluation for the limiting TV formula."""

from collections import defaultdict
from itertools import product
from math import log, sqrt

import numpy as np


def contexts(alphabet, column_law, h):
    """Return weights of joint endpoint contexts, one word per row."""
    n = len(next(iter(column_law)))
    result = {}
    for cols in product(column_law, repeat=h):
        rows = tuple(tuple(col[i] for col in cols) for i in range(n))
        weight = 1
        for col in cols:
            weight *= column_law[col]
        result[rows] = weight
    return result


def imbalance(first, last):
    """Sparse row-wise list of the two signed vertex imbalances, or None."""
    return tuple(None if u == v else (u, v) for u, v in zip(first, last))


def boundary_weights(alphabet, column_law, h):
    weights = contexts(alphabet, column_law, h)
    summed = defaultdict(lambda: 0)
    for first, a in weights.items():
        for last, b in weights.items():
            summed[imbalance(first, last)] += a * b
    return dict(summed)


def free_words(alphabet, n, k, anchor):
    return tuple((row, wd) for row in range(n) for wd in product(alphabet, repeat=k)
                 if wd[-1] != anchor)


def covariance_terms(alphabet, column_law, k, anchor):
    """Return free coordinates, common row-product means and lag matrices."""
    n = len(next(iter(column_law)))
    free = free_words(alphabet, n, k, anchor)
    marginal = defaultdict(lambda: 0)
    pair = defaultdict(lambda: 0)
    for column, prob in column_law.items():
        for row, a in enumerate(column):
            marginal[row, a] += prob
            for other, b in enumerate(column):
                pair[row, other, a, b] += prob
    means = []
    for row, pattern in free:
        prob = 1
        for a in pattern:
            prob *= marginal[row, a]
        means.append(prob)

    lags = []
    for lag in range(k):
        coefficients = []
        for i, (row, word) in enumerate(free):
            coefficients.append([])
            for j, (other, word2) in enumerate(free):
                value = 1
                for u in range(k+lag):
                    if u < lag:
                        value *= marginal[row, word[u]]
                    elif u < k:
                        value *= pair[row, other, word[u], word2[u-lag]]
                    else:
                        value *= marginal[other, word2[u-lag]]
                coefficients[-1].append(value - means[i]*means[j])
        lags.append(coefficients)
    return free, means, lags


def covariance(alphabet, column_law, k, anchor):
    _, _, raw = covariance_terms(alphabet, column_law, k, anchor)
    mat = np.asarray(raw[0], dtype=float)
    for lag in raw[1:]:
        lag = np.asarray(lag, dtype=float)
        mat += lag + lag.T
    return mat


def limiting_tv(alphabet, p, q, k, anchor, sample_size, seed=0, tail=.01):
    """Estimate the limit with a bounded-mixture Monte Carlo integrand.

    The returned radius is the Hoeffding Monte Carlo radius at failure probability
    tail under exact sampling. Floating-point arithmetic is used in this code.
    """
    if sample_size < 1 or not 0 < tail < 1:
        raise ValueError("positive sample count and a tail probability in (0,1) required")
    target_rows = len(next(iter(p)))
    for row in range(target_rows):
        for base in alphabet:
            first = sum(w for col, w in p.items() if col[row] == base)
            second = sum(w for col, w in q.items() if col[row] == base)
            if abs(first-second) > 1e-12:
                raise ValueError("the Gaussian comparison requires equal row marginals")
    covs = [covariance(alphabet, law, k, anchor) for law in (p, q)]
    endpoint = [boundary_weights(alphabet, law, k-1) for law in (p, q)]
    labels = list(endpoint[0])
    if set(labels) != set(endpoint[1]):
        raise ValueError("the exact-limit formula expects full support under both laws")
    probs = [np.array([weights[key] for key in labels], dtype=float) for weights in endpoint]
    rng = np.random.default_rng(seed)
    index = rng.integers(2, size=sample_size)
    values = np.zeros(sample_size)
    lower = [np.linalg.cholesky(cov) for cov in covs]
    log_normalizers = [-np.log(np.diag(chol)).sum() for chol in lower]

    for selected in range(2):
        count = int(np.sum(index == selected))
        classes = rng.choice(len(labels), size=count, p=probs[selected])
        noise = rng.normal(size=(len(covs[0]), count))
        x = lower[selected] @ noise
        terms = []
        for j in range(2):
            standardized = np.linalg.solve(lower[j], x)
            terms.append(
                np.log(probs[j][classes]) + log_normalizers[j]
                - np.sum(standardized**2, axis=0)/2
            )
        values[index == selected] = abs(np.tanh((terms[0]-terms[1])/2))
    radius = sqrt(log(2/tail)/(2*sample_size))
    return float(values.mean()), radius
