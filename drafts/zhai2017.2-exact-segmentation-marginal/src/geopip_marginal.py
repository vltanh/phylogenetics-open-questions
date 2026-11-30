#!/usr/bin/env python3
"""Exact empty-segment elimination for a fixed alignment under iid-category GeoPIP.

The table API uses Fraction throughout. The PIP API consumes the published
pruning outputs and works in log space. Neither API estimates a tree or an MSA.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
from typing import Callable


def rational(x) -> Fraction:
    return x if isinstance(x, Fraction) else Fraction(str(x))


def table_marginal(rho, empty, blocks):
    """Return exact likelihood and count moments for endpoint-indexed block weights.

    blocks[i][j] is B(i,j), for 0 <= i < j <= n. Entries on/below the
    diagonal are ignored. A probability interpretation additionally requires
    that these weights and `empty` come from one normalized block law.
    """
    rho, empty = rational(rho), rational(empty)
    if not (0 < rho <= 1 and 0 <= empty <= 1):
        raise ValueError("Require 0 < rho <= 1 and 0 <= empty <= 1")
    n = len(blocks) - 1
    if n < 0 or any(len(row) != n + 1 for row in blocks):
        raise ValueError("blocks must be a nonempty square matrix")
    b = [[rational(x) for x in row] for row in blocks]
    if any(b[i][j] < 0 for i in range(n + 1) for j in range(i + 1, n + 1)):
        raise ValueError("Block weights must be nonnegative")
    q = 1 - rho
    s = q * empty
    den = 1 - s
    closure = 1 / den
    if n == 0:
        likelihood = rho * empty * closure
        return {
            "likelihood": likelihood,
            "expected_visible_blocks": Fraction(0) if likelihood else None,
            "expected_total_blocks": closure if likelihood else None,
            "boundary_probabilities": [],
            "segment_probabilities": [],
        }
    t = q * closure
    suffix = [Fraction(0)] * (n + 1)
    moment = [Fraction(0)] * (n + 1)
    suffix[n] = Fraction(1)
    for i in range(n - 1, -1, -1):
        suffix[i] = t * sum(b[i][j] * suffix[j] for j in range(i + 1, n + 1))
        moment[i] = t * sum(
            b[i][j] * (suffix[j] + moment[j]) for j in range(i + 1, n + 1)
        )
    visible_mass = sum(b[0][j] * suffix[j] for j in range(1, n + 1))
    count_mass = sum(b[0][j] * (suffix[j] + moment[j]) for j in range(1, n + 1))
    likelihood = rho * closure**2 * visible_mass
    if visible_mass == 0:
        return {
            "likelihood": likelihood,
            "expected_visible_blocks": None,
            "expected_total_blocks": None,
            "boundary_probabilities": None,
            "segment_probabilities": None,
        }
    mean_visible = count_mass / visible_mass
    mean_total = (mean_visible + s) / den

    # These extra diagnostics use the usual prefix/suffix decomposition.
    # Their exact-rational implementation is checked against complete finite
    # skeleton enumeration; no separate Lean theorem is claimed for them.
    prefix = [Fraction(0)] * (n + 1)
    prefix[0] = Fraction(1)
    first_mass = [Fraction(0)] * (n + 1)
    for j in range(1, n + 1):
        first_mass[j] = sum(prefix[i] * b[i][j] for i in range(j))
        prefix[j] = t * first_mass[j]
    boundaries = [
        t * first_mass[j]
        * sum(b[j][k] * suffix[k] for k in range(j + 1, n + 1))
        / visible_mass
        for j in range(1, n)
    ]
    segments = [
        {"start": i, "end": j,
         "probability": prefix[i] * b[i][j] * suffix[j] / visible_mass}
        for i in range(n) for j in range(i + 1, n + 1)
    ]
    return {
        "likelihood": likelihood,
        "expected_visible_blocks": mean_visible,
        "expected_total_blocks": mean_total,
        "boundary_probabilities": boundaries,
        "segment_probabilities": segments,
    }


def _logsum(values) -> float:
    values = list(values)
    m = max(values, default=-math.inf)
    if m == -math.inf:
        return m
    return m + math.log(math.fsum(math.exp(v - m) for v in values))


def _log1mexp(a: float) -> float:
    """log(1-exp(a)) for a <= 0, retaining precision near zero."""
    if a > 0:
        raise ValueError("Expected a nonpositive log probability")
    if a == 0:
        return -math.inf
    return math.log(-math.expm1(a)) if a > -math.log(2) else math.log1p(-math.exp(a))


def pip_log_marginal(rho: float, categories: list[dict]):
    """Published PIP block formula + exact segmentation DP, evaluated in log space.

    Each category supplies weight, nu, empty_column_probability, and the
    single-column probabilities returned by PIP peeling for the fixed MSA.
    No positive observed column can be all-gap. Pruning is an upstream input.
    """
    rho = float(rho)
    if not (0 < rho <= 1) or not categories:
        raise ValueError("Require 0 < rho <= 1 and at least one category")
    n = len(categories[0]["column_probabilities"])
    if any(len(c["column_probabilities"]) != n for c in categories):
        raise ValueError("All categories must describe the same alignment")
    weights = [float(c["weight"]) for c in categories]
    if any(w < 0 or not math.isfinite(w) for w in weights) or not math.isclose(
        math.fsum(weights), 1.0, rel_tol=1e-12, abs_tol=1e-12
    ):
        raise ValueError("Category weights must be a probability vector")
    logweights = [math.log(w) if w else -math.inf for w in weights]
    nus, logempty, logcolumns = [], [], []
    for c in categories:
        nu = float(c["nu"])
        p0 = float(c["empty_column_probability"])
        probs = list(map(float, c["column_probabilities"]))
        if not math.isfinite(nu) or nu < 0 or not (0 <= p0 <= 1):
            raise ValueError("Require finite nu >= 0 and empty-column probability in [0,1]")
        if any(not (0 <= p <= 1) for p in probs):
            raise ValueError("Column probabilities must lie in [0,1]")
        nus.append(nu)
        logempty.append(nu * (p0 - 1))
        logcolumns.append([math.log(p) if p else -math.inf for p in probs])
    loge = _logsum(w + e for w, e in zip(logweights, logempty))
    # Harmless floating point roundoff in a weighted sum of probabilities.
    loge = min(0.0, loge)
    logrho = math.log(rho)
    logq = math.log1p(-rho) if rho < 1 else -math.inf
    logden = _logsum([logrho, logq + _log1mexp(loge)])
    if n == 0:
        loglik = logrho + loge - logden
        return {
            "log_likelihood": loglik,
            "expected_visible_blocks": 0.0 if loglik != -math.inf else None,
            "expected_total_blocks": math.exp(-logden) if loglik != -math.inf else None,
        }
    logb = [[-math.inf] * (n + 1) for _ in range(n + 1)]
    lognu = [math.log(nu) if nu else -math.inf for nu in nus]
    for i in range(n):
        terms = list(logempty)
        for j in range(i + 1, n + 1):
            length = j - i
            terms = [a + ln + lp[j - 1] - math.log(length)
                     for a, ln, lp in zip(terms, lognu, logcolumns)]
            logb[i][j] = _logsum(w + a for w, a in zip(logweights, terms))
    logt = logq - logden
    f, moment = [-math.inf] * (n + 1), [-math.inf] * (n + 1)
    f[n] = 0.0
    for i in range(n - 1, -1, -1):
        f[i] = logt + _logsum(logb[i][j] + f[j] for j in range(i + 1, n + 1))
        moment[i] = logt + _logsum(
            logb[i][j] + _logsum([f[j], moment[j]]) for j in range(i + 1, n + 1)
        )
    g = _logsum(logb[0][j] + f[j] for j in range(1, n + 1))
    jm = _logsum(logb[0][j] + _logsum([f[j], moment[j]]) for j in range(1, n + 1))
    if g == -math.inf:
        return {"log_likelihood": -math.inf, "expected_visible_blocks": None,
                "expected_total_blocks": None}
    mean_visible = math.exp(jm - g)
    s = math.exp(logq + loge)
    return {
        "log_likelihood": logrho - 2 * logden + g,
        "expected_visible_blocks": mean_visible,
        "expected_total_blocks": (mean_visible + s) * math.exp(-logden),
    }


def _jsonable(obj):
    if isinstance(obj, Fraction):
        return str(obj)
    if isinstance(obj, float) and not math.isfinite(obj):
        return "-Infinity" if obj < 0 else "Infinity"
    if isinstance(obj, dict):
        return {k: _jsonable(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [_jsonable(v) for v in obj]
    return obj


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON input, mode 'table' or 'pip'")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    mode = data.get("mode", "table")
    if mode == "table":
        result = table_marginal(data["rho"], data["empty"], data["blocks"])
    elif mode == "pip":
        result = pip_log_marginal(data["rho"], data["categories"])
    else:
        raise ValueError("mode must be 'table' or 'pip'")
    print(json.dumps(_jsonable(result), indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
