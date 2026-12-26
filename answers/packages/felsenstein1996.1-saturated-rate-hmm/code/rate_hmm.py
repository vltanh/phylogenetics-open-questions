"""Evaluate and identify saturating, periodic two-tip rate HMMs."""

import argparse
from itertools import product
import json
from math import expm1, inf, isclose, isfinite, log, log1p, sqrt


def effective_rate(link, gamma, multiplier, regional_rate):
    """Map the product of a known multiplier and a hidden rate to an effective rate."""
    if link not in {"rational", "exponential"}:
        raise ValueError("Use the rational or exponential link.")
    value = multiplier * regional_rate
    if not all(isfinite(item) and item >= 0 for item in (gamma, multiplier, regional_rate, value)):
        raise ValueError("The multiplier, rate, product, and saturation parameter must be finite and nonnegative.")
    if gamma == 0:
        return value
    scaled = gamma * value
    if scaled == 0:
        return value
    if link == "rational":
        return value / (1 + scaled) if isfinite(scaled) else 1 / gamma
    return -expm1(-scaled) / gamma


def forward_loglik(emissions, stationary, persistence):
    """Run the refresh-HMM forward recursion on supplied pruning likelihoods."""
    stationary = tuple(stationary)
    if (
        not stationary or any(not isfinite(p) or p < 0 for p in stationary)
        or not isclose(sum(stationary), 1) or not 0 <= persistence <= 1
    ):
        raise ValueError("Use stationary probabilities summing to one and persistence in [0, 1].")

    current = stationary
    log_likelihood = 0.0
    for likelihood in emissions:
        likelihood = tuple(likelihood)
        if len(likelihood) != len(stationary) or any(not 0 <= value <= 1 for value in likelihood):
            raise ValueError("Each column requires one pruning probability in [0, 1] per state.")
        current = tuple(
            e * (persistence * previous + (1 - persistence) * f)
            for e, previous, f in zip(likelihood, current, stationary)
        )
        scale = sum(current)
        if scale == 0:
            return -inf
        log_likelihood += log(scale)
        current = tuple(x / scale for x in current)
    return log_likelihood


def mismatch_probability(distance, rate):
    return -0.75 * expm1(-4 * distance * rate / 3)


def pair_loglik(mismatches, multipliers, rates, stationary, persistence, distance, gamma, link):
    """Evaluate the Jukes–Cantor mismatch likelihood for a periodic design."""
    if not isfinite(distance) or distance <= 0 or not multipliers:
        raise ValueError("Use a positive calibrated distance and at least one phase multiplier.")
    if len(rates) != len(stationary):
        raise ValueError("Supply one regional rate per state.")
    probabilities = [
        tuple(mismatch_probability(distance, effective_rate(link, gamma, multiplier, rate))
              for rate in rates)
        for multiplier in multipliers
    ]
    def columns():
        for i, observation in enumerate(mismatches):
            if observation not in (0, 1):
                raise ValueError("The mismatch observations must be zero or one.")
            probs = probabilities[i % len(multipliers)]
            yield probs if observation else tuple(1 - p for p in probs)

    return forward_loglik(columns(), stationary, persistence)


def recover_phase(law, period, distance):
    """Invert one normalized probability table over the eight binary triples."""
    triples = tuple(product((0, 1), repeat=3))
    if len(law) != len(triples) or any(not 0 <= mass <= 1 for mass in law) or not isclose(sum(law), 1):
        raise ValueError("Supply eight triple probabilities in lexicographic order, summing to one.")
    mean = sum(s[0] * mass for s, mass in zip(triples, law))
    covariance1 = sum((s[0] - mean) * (s[1] - mean) * mass for s, mass in zip(triples, law))
    covariance2 = sum((s[0] - mean) * (s[2] - mean) * mass for s, mass in zip(triples, law))
    third = sum((s[0] - mean) * (s[1] - mean) * (s[2] - mean) * mass
                for s, mass in zip(triples, law))
    if not 0 < covariance2 < covariance1:
        raise ValueError("The triple moments require positive, non-unit phase persistence.")
    theta = covariance2 / covariance1
    variance = covariance1 / theta
    signed_gap = third / (theta * theta * variance)
    gap = sqrt(signed_gap * signed_gap + 4 * variance)
    pi = 0.5 * (1 - signed_gap / gap)
    low = mean - pi * gap
    high = low + gap
    if -1e-10 < low < 0:
        low = 0
    if not 0 <= low < high < 0.75:
        raise ValueError("The recovered mismatch probabilities fall outside the calibrated model.")
    effective = tuple(-3 / (4 * distance) * log1p(-4 * p / 3) for p in (low, high))
    return pi, theta ** (1 / period), effective


def recover(period, distance, multiplier_p, multiplier_q, law_p, law_q, link):
    """Recover parameters from two same-phase triple laws."""
    if not (
        isinstance(period, int) and period >= 2 and isfinite(distance) and distance > 0
        and 0 < multiplier_p < multiplier_q and isfinite(multiplier_q)
    ) or link not in {"rational", "exponential"}:
        raise ValueError("Use period at least two, positive distance, and 0 < p < q.")
    pi, persistence, vp = recover_phase(law_p, period, distance)
    pi_q, persistence_q, vq = recover_phase(law_q, period, distance)
    if not (isclose(pi, pi_q, abs_tol=1e-8) and isclose(persistence, persistence_q, abs_tol=1e-8)):
        raise ValueError("The phase triples imply different hidden chains.")
    p = multiplier_p
    q = multiplier_q
    ratio = vq[1] / vp[1]
    if isclose(ratio, q / p, rel_tol=1e-9):
        gamma = 0.0
        rates = tuple(value / p for value in vp)
    elif not 1 < ratio < q / p:
        raise ValueError("The effective-rate ratio falls outside the saturating family.")
    elif link == "rational":
        gamma = (q / vq[1] - p / vp[1]) / (q - p)
        rates = tuple(value / (p * (1 - gamma * value)) for value in vp)
    else:
        def ratio_at(z):
            return expm1(-q * z) / expm1(-p * z)

        lower, upper = 0.0, 1 / p
        while ratio_at(upper) > ratio:
            upper *= 2
        for _ in range(100):
            midpoint = (lower + upper) / 2
            if ratio_at(midpoint) > ratio:
                lower = midpoint
            else:
                upper = midpoint
        z = (lower + upper) / 2
        gamma = -expm1(-p * z) / vp[1]
        rates = tuple(-log1p(-gamma * value) / (gamma * p) for value in vp)

    if not all(isclose(effective_rate(link, gamma, q, r), v, rel_tol=1e-7, abs_tol=1e-9)
               for r, v in zip(rates, vq)):
        raise ValueError("The two phase triples do not fit the selected link.")
    return {"pi": pi, "persistence": persistence, "rates": rates, "gamma": gamma}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("likelihood", "recover"))
    parser.add_argument("input", type=argparse.FileType("r"), help="JSON input or - for stdin")
    args = parser.parse_args()
    with args.input as source:
        data = json.load(source)
    if args.action == "recover":
        result = recover(**data)
    else:
        likelihood = pair_loglik(**data)
        result = {"log_likelihood": likelihood if isfinite(likelihood) else None}
    print(json.dumps(result, allow_nan=False))


if __name__ == "__main__":
    main()
