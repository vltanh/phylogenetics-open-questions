"""Finite-base concentration update for h(alpha)=(1+alpha)^(-2).

Gamma arguments are shape/rate. Floating-point sampling is illustrative;
the exact identities and structural tests are in verify.py.
"""
from __future__ import annotations
import math
import random
from collections.abc import Mapping


def _logaddexp(a: float, b: float) -> float:
    hi, lo = max(a, b), min(a, b)
    return hi + math.log1p(math.exp(lo - hi))


def _loggamma_sample(shape: float, rng: random.Random) -> float:
    if not (math.isfinite(shape) and shape > 0):
        raise ValueError("Gamma shape must be finite and positive")
    if shape < 1:
        u = 1.0 - rng.random()
        return math.log(rng.gammavariate(shape + 1, 1)) + math.log(u) / shape
    return math.log(rng.gammavariate(shape, 1))


def logbeta_sample(a: float, b: float, rng: random.Random) -> float:
    x, y = _loggamma_sample(a, rng), _loggamma_sample(b, rng)
    # -log(1+exp(y-x)), without catastrophic cancellation when x is very small.
    z = y - x
    return -(z + math.log1p(math.exp(-z))) if z > 0 else -math.log1p(math.exp(z))


def validate(counts: Mapping[str, int], base: Mapping[str, float]) -> int:
    if not counts or any(not isinstance(n, int) or n <= 0 for n in counts.values()):
        raise ValueError("Use positive integer counts for occupied topologies")
    if any(t not in base or not math.isfinite(base[t]) or not 0 < base[t] <= 1 for t in counts):
        raise ValueError("Every occupied topology needs a positive base probability")
    if sum(base[t] for t in counts) > 1 + 1e-12:
        raise ValueError("Occupied base probabilities cannot sum above one")
    return sum(counts.values())


def update_alpha(alpha: float, counts: Mapping[str, int], base: Mapping[str, float],
                 rng: random.Random) -> float:
    """One exact-in-law block Gibbs step, subject to floating-point arithmetic.

    K includes additional tables at already occupied topologies. Replacing K
    with len(counts) changes the target and is incorrect for a finite base.
    Work: n indicator decisions and a constant number of standard random draws.
    """
    n = validate(counts, base)
    if not (math.isfinite(alpha) and alpha > 0):
        raise ValueError("alpha must be finite and positive")
    tables = len(counts)  # each j=0 indicator is deterministically one
    for t, count in counts.items():
        ap = alpha * base[t]
        for j in range(1, count):
            # Stable equivalent of ap/(ap+j), including large alpha.
            probability = 1.0 / (1.0 + j / ap) if ap else 0.0
            tables += rng.random() < probability
    rate_aux = rng.gammavariate(2.0, 1.0 / (1.0 + alpha))
    log_eta = logbeta_sample(alpha, float(n), rng)
    rate = rate_aux - log_eta
    if not (math.isfinite(rate) and rate > 0):
        raise FloatingPointError("Concentration conditional is outside floating-point range")
    result = rng.gammavariate(tables + 1.0, 1.0 / rate)
    if not (math.isfinite(result) and result > 0):
        raise FloatingPointError("Concentration draw is outside floating-point range")
    return result


def log_gtm_kernel(alpha: float, counts: Mapping[str, int], base: Mapping[str, float]) -> float:
    """Exact finite-base log kernel, evaluated in O(n) arithmetic operations."""
    n = validate(counts, base)
    if not (math.isfinite(alpha) and alpha > 0):
        raise ValueError("alpha must be finite and positive")
    la = math.log(alpha)
    numerator = []
    for t, count in counts.items():
        lap = la + math.log(base[t])
        numerator.extend(lap if j == 0 else _logaddexp(lap, math.log(j)) for j in range(count))
    denominator = [la if j == 0 else _logaddexp(la, math.log(j)) for j in range(n)]
    return math.fsum(numerator) - math.fsum(denominator)


if __name__ == "__main__":
    rng = random.Random(20261129)
    alpha = 1.0
    samples = []
    for i in range(30000):
        alpha = update_alpha(alpha, {"A": 2}, {"A": 0.5}, rng)
        if i >= 3000:
            samples.append(1 / (1 + alpha))
    print({"example": "two genes, same topology, base mass 1/2",
           "mean_normalized_concordance": sum(samples) / len(samples),
           "exact_mean": 5 / 9,
           "note": "illustration only; not a mixing or error certificate"})
