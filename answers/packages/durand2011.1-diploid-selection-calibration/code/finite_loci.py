#!/usr/bin/env python3
"""Exact finite-locus D law under supplied diploid viability-selection parameters.

Standard independent categorical convolution: O(n^3) rational operations and
O(n^2) stored states. The separate mean calculation uses O(n^2) operations.
No asymptotic approximation, fitted-parameter uncertainty, or linkage correction.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction as F
import json
from pathlib import Path
from typing import Iterable

Trial = tuple[F, F]


def rational(value: object) -> F:
    if isinstance(value, bool) or not isinstance(value, (str, int, float, F)):
        raise ValueError(f"Expected an integer or rational string, got {value!r}")
    return value if isinstance(value, F) else F(str(value))


def selected_trial(a: F, h: F, b: F, x: F, z: F) -> Trial:
    if min(a, h, b) <= 0 or not 0 < x < 1 or not 0 <= z <= 1:
        raise ValueError("Require positive fitnesses, 0 < x < 1, and 0 <= z <= 1")
    mean_fitness = a * (1 - x) ** 2 + 2 * h * x * (1 - x) + b * x**2
    selected = (h * x * (1 - x) + b * x**2) / mean_fitness
    return z * (1 - x) * selected, z * x * (1 - selected)


def validate_trials(trials: Iterable[Trial]) -> list[Trial]:
    trials = list(trials)
    for a, b in trials:
        if a < 0 or b < 0 or a + b > 1:
            raise ValueError("Every trial requires A >= 0, B >= 0, A+B <= 1")
    return trials


def count_law(trials: Iterable[Trial]) -> dict[tuple[int, int], F]:
    """P(N_ABBA=a,N_BABA=b), including (0,0)."""
    law = {(0, 0): F(1)}
    for a, b in validate_trials(trials):
        updated: defaultdict[tuple[int, int], F] = defaultdict(F)
        for (na, nb), mass in law.items():
            updated[na, nb] += (1 - a - b) * mass
            updated[na + 1, nb] += a * mass
            updated[na, nb + 1] += b * mass
        law = {counts: mass for counts, mass in updated.items() if mass}
    return law


def signed_count_moments(trials: Iterable[Trial]) -> tuple[list[F], list[F]]:
    """F[m]=P(M=m), S[m]=E[(N_ABBA-N_BABA) 1{M=m}]."""
    probability, signed = [F(1)], [F(0)]
    for a, b in validate_trials(trials):
        t, delta = a + b, a - b
        next_p, next_s = [F(0)] * (len(probability) + 1), [F(0)] * (len(signed) + 1)
        for m, mass in enumerate(probability):
            next_p[m] += (1 - t) * mass
            next_p[m + 1] += t * mass
            next_s[m] += (1 - t) * signed[m]
            next_s[m + 1] += t * signed[m] + delta * mass
        probability, signed = next_p, next_s
    return probability, signed


def conditional_mean_fast(trials: Iterable[Trial]) -> F | None:
    probability, signed = signed_count_moments(trials)
    informative = 1 - probability[0]
    if not informative:
        return None
    return sum((signed[m] / m for m in range(1, len(signed))), F(0)) / informative


def report(trials: Iterable[Trial], threshold: F | None = None,
           include_distribution: bool = False) -> dict:
    trials = validate_trials(trials)
    law = count_law(trials)
    empty = law.get((0, 0), F(0))
    informative = 1 - empty
    total_a, total_b = sum((a for a, _ in trials), F(0)), sum((b for _, b in trials), F(0))
    out = {
        "loci": len(trials),
        "count_states": len(law),
        "no_informative_locus_probability": str(empty),
        "conditioning_probability": str(informative),
        "ratio_of_expected_counts": str((total_a - total_b) / (total_a + total_b))
            if total_a + total_b else None,
        "conditional_mean": None,
        "conditional_variance": None,
        "conditioning": "M = N_ABBA + N_BABA > 0",
        "assumptions": "Independent loci; supplied frequencies and fitnesses are fixed and known.",
    }
    if not informative:
        out["status"] = "undefined: M=0 with probability one"
        if include_distribution:
            out["count_law"] = [{"ABBA": a, "BABA": b, "probability": str(p)}
                                for (a, b), p in sorted(law.items())]
            out["conditional_ratio_law"] = []
        return out
    ratio_law: defaultdict[F, F] = defaultdict(F)
    for (na, nb), mass in law.items():
        if na + nb:
            ratio_law[F(na - nb, na + nb)] += mass / informative
    mean = sum((d * p for d, p in ratio_law.items()), F(0))
    variance = sum(((d - mean) ** 2 * p for d, p in ratio_law.items()), F(0))
    if mean != conditional_mean_fast(trials):
        raise ArithmeticError("Count-law and quadratic-time mean calculations disagree")
    out.update(status="exact", conditional_mean=str(mean), conditional_variance=str(variance))
    if threshold is not None:
        out["threshold"] = str(threshold)
        out["conditional_upper_tail"] = str(sum((p for d, p in ratio_law.items() if d >= threshold), F(0)))
        out["conditional_lower_tail"] = str(sum((p for d, p in ratio_law.items() if d <= threshold), F(0)))
    if include_distribution:
        out["count_law"] = [{"ABBA": a, "BABA": b, "probability": str(p)}
                            for (a, b), p in sorted(law.items())]
        out["conditional_ratio_law"] = [{"D": str(d), "probability": str(p)}
                                        for d, p in sorted(ratio_law.items())]
    return out


def parse_model(data: dict) -> list[Trial]:
    """Input is either biological loci or an explicitly supplied categorical law."""
    if "loci" in data and "trials" in data:
        raise ValueError("Specify loci or trials, not both")
    if "trials" in data:
        return validate_trials([(rational(row["abba"]), rational(row["baba"]))
                                for row in data["trials"]])
    if "loci" not in data:
        raise ValueError("Input needs a loci or trials array")
    trials = []
    for row in data["loci"]:
        fitness = row.get("fitness", data.get("fitness"))
        if not isinstance(fitness, list) or len(fitness) != 3:
            raise ValueError("Supply fitness [AA, AB, BB], globally or at each locus")
        a, h, b = map(rational, fitness)
        trials.append(selected_trial(a, h, b, rational(row["x"]), rational(row.get("z", 1))))
    return trials


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path, help="JSON with fitness/loci or supplied trial probabilities")
    parser.add_argument("--threshold", type=rational, help="Exact D threshold; reports both inclusive conditional tails")
    parser.add_argument("--distribution", action="store_true", help="Include the complete count and conditional ratio laws")
    args = parser.parse_args()
    try:
        data = json.loads(args.model.read_text())
        result = report(parse_model(data), args.threshold, args.distribution)
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
