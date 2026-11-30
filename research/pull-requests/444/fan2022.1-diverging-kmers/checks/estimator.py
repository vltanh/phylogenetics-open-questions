"""Whole-spectrum lag estimator for stationary CFN sequences.

The public inference API accepts only oriented k-mer multiplicities. Positions,
sequence fragments, and alignment data are not additional inputs.
"""
from collections import Counter, defaultdict
from itertools import combinations
from math import log


def spectrum(sequence, k):
    if not 1 <= k <= len(sequence):
        raise ValueError("require 1 <= k <= sequence length")
    return Counter(tuple(sequence[i:i+k]) for i in range(len(sequence)-k+1))


def recover_lags(counts, m, k):
    """Return (R, L, lag sums), or None for balanced endpoint flow.

    Valid inputs are spectra of binary words of length m. A balanced spectrum
    has the same initial and final (k-1)-word, and is deliberately rejected.
    """
    if not 2 <= k <= m:
        raise ValueError("require 2 <= k <= m")
    if sum(counts.values()) != m-k+1:
        raise ValueError("multiplicities do not match m and k")
    balance = defaultdict(int)
    for word, count in counts.items():
        if len(word) != k or any(a not in (-1, 1) for a in word):
            raise ValueError("use length-k tuples of signs -1,+1")
        if not isinstance(count, int) or count < 0:
            raise ValueError("multiplicities must be nonnegative integers")
        balance[word[:-1]] += count
        balance[word[1:]] -= count
    nonzero = {word: value for word, value in balance.items() if value}
    if not nonzero:
        return None
    tails = [word for word, value in nonzero.items() if value == -1]
    heads = [word for word, value in nonzero.items() if value == 1]
    if len(nonzero) != 2 or len(tails) != 1 or len(heads) != 1:
        raise ValueError("invalid endpoint flow for a single linear word")
    tail = tails[0]
    R = min(k-1, m//2)
    L = m-R
    lag_sums = []
    for r in range(1, R+1):
        observed = sum(count*word[0]*word[r] for word, count in counts.items())
        correction = sum(tail[j]*tail[j+r] for j in range(k-R-1))
        lag_sums.append(observed+correction)
    return R, L, lag_sums


def estimate_squared_correlations(spectra, m, k):
    """Estimate exp(-4 distance) for each leaf pair, or abstain globally."""
    features = {name: recover_lags(counts, m, k) for name, counts in spectra.items()}
    if any(value is None for value in features.values()):
        return None
    estimates = {}
    for a, b in combinations(features, 2):
        R, L, x = features[a]
        _, _, y = features[b]
        raw = sum(u*v for u, v in zip(x, y))/(R*L)
        estimates[a, b] = max(0.0, min(1.0, raw))
    return estimates


def distance_from_squared_correlation(q):
    """CFN convention: the sign flips at rate one along an edge."""
    if not 0 < q <= 1:
        raise ValueError("positive squared correlation required")
    return -log(q)/4


def risk_bound(m, k, leaves, epsilon):
    """Conservative simultaneous pairwise error bound from the manuscript."""
    if not 2 <= k <= m or epsilon <= 0:
        raise ValueError("invalid bound parameters")
    R = min(k-1, m//2)
    L = m-R
    return min(1.0, leaves*2.0**(-(k-1))
               + leaves*(leaves-1)/2*(3/R+4/L)/epsilon**2)
