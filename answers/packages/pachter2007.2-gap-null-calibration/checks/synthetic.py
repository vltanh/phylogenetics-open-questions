"""Authentic fitted pair-HMM posteriors on artificial binary sequence pairs."""

from functools import cache
from itertools import product
from random import Random

from gap_calibration import Posterior, Q, decode, fit_gap_factor


@cache
def fitted_pair_hmm(x, y):
    """Memoryless M/I/D choices with positive stop and biased match emissions."""
    n, m = len(x), len(y)
    coords = tuple(product(range(n + 1), range(m + 1)))

    def outgoing(i, j):
        if i < n:
            yield i + 1, j, Q(1, 10)
        if j < m:
            yield i, j + 1, Q(1, 10)
        if i < n and j < m:
            yield i + 1, j + 1, (Q(9, 40) if x[i] == y[j] else Q(1, 40))

    forward = {point: Q(0) for point in coords}
    forward[0, 0] = Q(1)
    for i, j in coords:
        for a, b, weight in outgoing(i, j):
            forward[a, b] += forward[i, j] * weight
    backward = {(n, m): Q(1, 10)}
    for i, j in reversed(coords[:-1]):
        backward[i, j] = sum(weight * backward[a, b] for a, b, weight in outgoing(i, j))
    total = backward[0, 0]
    matches = tuple(tuple(forward[i, j] * (Q(9, 40) if x[i] == y[j] else Q(1, 40))
                          * backward[i + 1, j + 1] / total for j in range(m)) for i in range(n))
    return Posterior(matches, m)


def null_pairs(length):
    words = ["".join(word) for word in product("01", repeat=length)]
    return list(product(words, repeat=2))


def study():
    rng = Random(555)
    raw = null_pairs(4)
    controls = [rng.choice(raw) for _ in range(68)]
    alpha = Q(1, 10)
    gamma = fit_gap_factor(controls, fitted_pair_hmm, alpha)
    high_confidence = fit_gap_factor(controls, fitted_pair_hmm, alpha, delta=Q(1, 10))
    second = fit_gap_factor(controls, fitted_pair_hmm, alpha, minimum_matches=2)
    return raw, controls, gamma, high_confidence, second


def main():
    raw, controls, gamma, high_confidence, second = study()
    scores = [fitted_pair_hmm(x, y) for x, y in raw]
    print(f"Decoys={len(controls)}, exact raw null population={len(raw)}")
    print(f"gamma=1 any false matches: {sum(bool(decode(s, 1)) for s in scores)}/{len(raw)}")
    for cutoff, minimum in ((gamma, 1), (high_confidence, 1), (second, 2)):
        count = sum(len(decode(s, cutoff)) >= minimum for s in scores)
        print(f"gamma={cutoff}, at least {minimum} matches: {count}/{len(raw)}")
    positive = [(x, y) for x, y in raw if x == y]
    print(f"Same raw string with planted diagonal test: {sum(bool(decode(fitted_pair_hmm(x, y), gamma)) for x, y in positive)}/{len(positive)} retained")


if __name__ == "__main__":
    main()
