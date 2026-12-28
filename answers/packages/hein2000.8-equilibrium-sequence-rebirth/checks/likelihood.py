#!/usr/bin/env python3
"""Quadratic likelihood for equilibrium sequence rebirth.

The binomial model uses its closed form. An arbitrary finite positive target
uses an (n+1)-state killed-death exponential, never a whole-word exponential.
Floating-point output is a numerical evaluation of the exact formulas; no
rounding certificate is claimed. Log probabilities avoid ordinary underflow.
"""
import argparse
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import expm

NEG_INF = -math.inf


def logadd(a, b):
    if a == NEG_INF:
        return b
    if b == NEG_INF:
        return a
    hi, lo = (a, b) if a >= b else (b, a)
    return hi + math.log1p(math.exp(lo - hi))


def logprob(x):
    return NEG_INF if x == 0 else math.log(x)


def subsequence_log_score(x, y, P, alphabet):
    """Sum ordered embeddings in O((len(x)+1)*(len(y)+1)) time."""
    index = {a: i for i, a in enumerate(alphabet)}
    if any(a not in index for a in x + y):
        raise ValueError("A sequence contains a symbol outside the alphabet")
    row = [0.0] + [NEG_INF] * len(y)
    for i, a in enumerate(x):
        for j in range(min(i + 1, len(y)), 0, -1):
            emission = P[index[a], index[y[j - 1]]]
            term = NEG_INF if emission <= 0 else row[j - 1] + math.log(emission)
            row[j] = logadd(row[j], term)
    return row[-1]


def substitution_matrix(data, alphabet, pi, t):
    if "Q" in data:
        Q = np.asarray(data["Q"], dtype=float)
        if Q.shape != (len(alphabet), len(alphabet)) or not np.isfinite(Q).all():
            raise ValueError("Q must be a finite square matrix on the alphabet")
        off = Q.copy()
        np.fill_diagonal(off, 0)
        if np.min(off) < 0 or np.max(np.abs(Q.sum(axis=1))) > 1e-10:
            raise ValueError("Q must have nonnegative off-diagonal rates and zero row sums")
        if np.max(np.abs(pi @ Q)) > 1e-10:
            raise ValueError("pi must be stationary for Q")
        P = expm(t * Q)
        if np.min(P) < -1e-12:
            raise ArithmeticError("Substitution exponential lost nonnegativity")
        return np.maximum(P, 0)
    rate = float(data.get("substitution_rate", 1.0))
    if rate < 0 or not math.isfinite(rate):
        raise ValueError("substitution_rate must be finite and nonnegative")
    retention = math.exp(-rate * t)
    return retention * np.eye(len(alphabet)) + (1 - retention) * np.tile(pi, (len(alphabet), 1))


def compute(data):
    alphabet = list(data.get("alphabet", "ACGT"))
    if not alphabet or len(set(alphabet)) != len(alphabet):
        raise ValueError("The alphabet must contain distinct symbols")
    pi = np.asarray(data.get("pi", [1 / len(alphabet)] * len(alphabet)), dtype=float)
    if pi.shape != (len(alphabet),) or np.min(pi) < 0 or not np.isfinite(pi).all():
        raise ValueError("pi must contain finite nonnegative probabilities")
    if abs(pi.sum() - 1) > 1e-12:
        raise ValueError("pi must sum to one")
    x, y = list(data["ancestor"]), list(data["descendant"])
    n, m = len(x), len(y)
    death, t = float(data["deletion_rate"]), float(data["time"])
    if min(death, t) < 0 or not all(map(math.isfinite, [death, t])):
        raise ValueError("Deletion rate and time must be finite and nonnegative")
    P = substitution_matrix(data, alphabet, pi, t)
    logF = subsequence_log_score(x, y, P, alphabet)
    index = {a: i for i, a in enumerate(alphabet)}

    if "length_probabilities" in data:
        mass = list(map(float, data["length_probabilities"]))
        while len(mass) > 1 and mass[-1] == 0:
            mass.pop()
        if not mass or min(mass) <= 0 or not all(map(math.isfinite, mass)):
            raise ValueError("Positive target support must be an initial segment, without holes")
        if abs(sum(mass) - 1) > 1e-12:
            raise ValueError("length_probabilities must sum to one")
        L = len(mass) - 1
        kappa = float(data.get("mean_rebirth_rate", death * L))
        if not math.isfinite(kappa) or kappa < death * L:
            raise ValueError("mean_rebirth_rate must be at least deletion_rate times maximum length")
        hazards = [kappa - death * j +
                   (death * (j + 1) * mass[j + 1] / mass[j] if j < L else 0)
                   for j in range(L + 1)]
        if n > L:
            raise ValueError("Ancestor length exceeds the target support")
        T = np.zeros((n + 1, n + 1))
        for j in range(n + 1):
            T[j, j] = -death * j - hazards[j]
            if j:
                T[j, j - 1] = death * j
        row = expm(t * T)[n]
        survival = float(row.sum())
        if not -1e-12 <= survival <= 1 + 1e-12:
            raise ArithmeticError("Killed length exponential lost substochasticity")
        survival = min(1.0, max(0.0, survival))
        logH = logprob(survival)
        logS = (logprob(max(0.0, float(row[m]))) + logF - math.log(math.comb(n, m))
                if m <= n else NEG_INF)
        length_log_mass = lambda k: logprob(mass[k]) if k <= L else NEG_INF
        mode = "arbitrary finite target / killed-death matrix"
    else:
        Lraw = data["capacity"]
        if isinstance(Lraw, bool) or int(Lraw) != Lraw or Lraw < 0:
            raise ValueError("capacity must be a nonnegative integer")
        L = int(Lraw)
        p = float(data["occupancy"])
        if not 0 < p < 1:
            raise ValueError("occupancy must lie strictly between zero and one")
        if n > L:
            raise ValueError("Ancestor length exceeds capacity")
        v = death * t / (1 - p)
        d = (1 - p) * (-math.expm1(-p * v)) / p
        logE = -v * (L - p * n)
        logH = logE + n * math.log1p(d)
        if logH > 1e-11:
            raise ArithmeticError("Closed-form survival exceeded one")
        logH = min(0.0, logH)
        if m > n or logF == NEG_INF or (d == 0 and m < n):
            logS = NEG_INF
        else:
            logS = logE + (n - m) * math.log(d) + logF if m < n else logE + logF
        def length_log_mass(k):
            if k > L:
                return NEG_INF
            return (math.lgamma(L + 1) - math.lgamma(k + 1) - math.lgamma(L - k + 1)
                    + k * math.log(p) + (L - k) * math.log1p(-p))
        kappa = death * L
        hazards = None
        mode = "binomial closed form"

    def eta_log(word):
        value = length_log_mass(len(word))
        for a in word:
            value += logprob(float(pi[index[a]]))
        return value

    log_eta_y, log_eta_x = eta_log(y), eta_log(x)
    log_reset_probability = logprob(-math.expm1(logH)) if logH != NEG_INF else 0.0
    logK = logadd(logS, log_eta_y + log_reset_probability)
    value = math.exp(logK) if logK != NEG_INF else 0.0
    result = {
        "mode": mode,
        "capacity": L,
        "mean_rebirth_rate": kappa,
        "log_likelihood": logK,
        "likelihood": value,
        "log_stationary_joint": log_eta_x + logK,
        "no_rebirth_probability_before_observation": math.exp(logH),
        "posterior_no_rebirth": (math.exp(logS - logK) if logK != NEG_INF else None),
        "arithmetic": "floating-point evaluation; logarithms retained when probabilities underflow",
    }
    if hazards is not None:
        result["hazards"] = hazards
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    try:
        result = compute(json.loads(args.input.read_text()))
    except (ValueError, ArithmeticError, KeyError) as error:
        raise SystemExit(str(error)) from error
    # JSON has no infinity literal; retain an unambiguous string for log(0).
    serialized = {key: ("-Infinity" if value == NEG_INF else value)
                  for key, value in result.items()}
    print(json.dumps(serialized, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
