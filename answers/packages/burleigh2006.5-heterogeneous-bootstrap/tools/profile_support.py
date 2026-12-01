#!/usr/bin/env python3
"""Exact support from heterogeneous finite tree profiles and additive candidate costs.

This is a diagnostic for supplied profiles/costs. It does not fit substitution
models, infer gene trees, or provide frequentist confidence coverage.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
import json
from pathlib import Path


def rational(value):
    if isinstance(value, bool) or not isinstance(value, (int, str)):
        raise ValueError("Use integers or exact rational/decimal strings, not JSON floats.")
    return Fraction(value)


def distribution(values, label):
    law = {key: rational(value) for key, value in values.items()}
    if not law or any(value < 0 for value in law.values()) or sum(law.values()) != 1:
        raise ValueError(f"{label}: probabilities must be nonnegative and sum exactly to 1.")
    return law


def read_problem(data):
    candidates = data["candidates"]
    if (not candidates or any(not isinstance(x, str) for x in candidates)
            or len(set(candidates)) != len(candidates)):
        raise ValueError("candidates must be distinct strings in a nonempty list.")
    genes = []
    for index, source in enumerate(data["genes"]):
        states = source["states"]
        p = distribution({t: s["probability"] for t, s in states.items()}, f"gene {index}")
        costs = {t: tuple(rational(v) for v in s["costs"]) for t, s in states.items()}
        if any(len(v) != len(candidates) for v in costs.values()):
            raise ValueError("Each state needs one cost per candidate.")
        q = source.get("alternative_profile")
        if q is not None:
            if set(q) != set(states):
                raise ValueError("Alternative profiles must use exactly the declared states.")
            q = distribution(q, f"alternative gene {index}")
        error = source.get("tv_radius")
        if error is not None:
            error = rational(error)
            if not 0 <= error <= 1:
                raise ValueError("tv_radius must lie in [0,1].")
            if q is not None and total_variation(p, q) > error:
                raise ValueError("A supplied alternative exceeds its asserted tv_radius.")
        genes.append({"name": source.get("name", f"locus-{index + 1}"),
                      "model_label": source.get("model_label", "unspecified"),
                      "p": p, "q": q, "costs": costs, "tv_radius": error})
    return candidates, genes


def total_variation(p, q):
    return sum(abs(p.get(t, 0) - q.get(t, 0)) for t in p.keys() | q.keys()) / 2


def product_radius(errors):
    survival = Fraction(1)
    for error in errors:
        survival *= 1 - error
    return 1 - survival


def exact_support(candidates, genes, alternative=False, max_states=200_000):
    """Convolve total cost vectors; subtract a common offset to merge states."""
    k = len(candidates)
    frontier = {tuple(Fraction(0) for _ in range(k)): Fraction(1)}
    largest = 1
    for gene in genes:
        law = gene["q"] if alternative else gene["p"]
        if law is None:
            raise ValueError("Every locus needs an alternative_profile for alternative analysis.")
        nxt = defaultdict(Fraction)
        for score, mass in frontier.items():
            for tree, probability in law.items():
                if not probability:
                    continue
                updated = tuple(a + b for a, b in zip(score, gene["costs"][tree]))
                offset = min(updated)
                normalized = tuple(x - offset for x in updated)
                nxt[normalized] += mass * probability
                if len(nxt) > max_states:
                    raise ValueError("Exact state budget exceeded; increase --max-states explicitly.")
        frontier = dict(nxt)
        largest = max(largest, len(frontier))
    result = [Fraction(0) for _ in candidates]
    for score, mass in frontier.items():
        best = min(score)
        winners = [j for j, cost in enumerate(score) if cost == best]
        for j in winners:
            result[j] += mass / len(winners)
    if sum(result) != 1:
        raise AssertionError("Output mass is not normalized.")
    return dict(zip(candidates, result)), largest


def interval(value, error):
    return [str(max(Fraction(0), value - error)), str(min(Fraction(1), value + error))]


def analyze(data, max_states=200_000):
    if max_states < 1:
        raise ValueError("max_states must be positive.")
    candidates, genes = read_problem(data)
    baseline, largest = exact_support(candidates, genes, max_states=max_states)
    output = {
        "interpretation": "Exact conditional bootstrap support; uniform random tie rule.",
        "model_labels": {g["name"]: g["model_label"] for g in genes},
        "baseline_support": {key: str(value) for key, value in baseline.items()},
        "maximum_reachable_score_states": largest,
        "scope": "Supplied profiles and candidate costs; no model fitting or confidence coverage.",
    }
    if all(g["tv_radius"] is not None for g in genes):
        error = product_radius(g["tv_radius"] for g in genes)
        output["asserted_profile_radius"] = str(error)
        output["sensitivity_intervals"] = {key: interval(value, error)
                                            for key, value in baseline.items()}
    if all(g["q"] is not None for g in genes):
        alternative, alt_largest = exact_support(candidates, genes, alternative=True,
                                                max_states=max_states)
        errors = [total_variation(g["p"], g["q"]) for g in genes]
        bound = product_radius(errors)
        if any(abs(baseline[key] - alternative[key]) > bound for key in baseline):
            raise AssertionError("The exact supports violate the proved sensitivity bound.")
        output["alternative_support"] = {key: str(value) for key, value in alternative.items()}
        output["actual_profile_distances"] = [str(value) for value in errors]
        output["actual_product_bound"] = str(bound)
        output["alternative_maximum_reachable_score_states"] = alt_largest
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON profiles, candidate costs, and optional radii")
    parser.add_argument("--max-states", type=int, default=200_000)
    args = parser.parse_args()
    try:
        print(json.dumps(analyze(json.loads(args.input.read_text()), args.max_states), indent=2))
    except (ValueError, KeyError, TypeError, ZeroDivisionError) as exc:
        parser.exit(2, f"Invalid input: {exc}\n")


if __name__ == "__main__":
    main()
