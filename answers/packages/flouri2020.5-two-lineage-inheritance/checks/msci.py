"""Evaluate locus-specific MSci models and posterior moments from complete DNA alignments.

The exact mode sums depend on the network and the alignment. They can be
reused across all candidate inheritance laws. Reported decimal endpoints
are rounded outwards.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
from typing import Any

from msci_exact import Expansion, integrate, likelihood
from msci_model import parse


def lower(q: Q, factor: int) -> Q:
    return Q((q * factor).__floor__(), factor)


@dataclass(frozen=True)
class Band:
    lo: Q
    hi: Q

    def __post_init__(self):
        if self.lo > self.hi:
            raise ArithmeticError("Empty enclosure")

    def __add__(self, other: Band) -> Band:
        return Band(self.lo + other.lo, self.hi + other.hi)

    def times(self, other: Band) -> Band:
        """Multiply nonnegative enclosures."""
        if min(self.lo, other.lo) < 0:
            raise ArithmeticError("Expected nonnegative factors")
        return Band(self.lo * other.lo, self.hi * other.hi)

    def ratio(self, other: Band) -> Band:
        if other.lo <= 0 or self.lo < 0:
            raise ArithmeticError("Need a strictly positive denominator")
        return Band(self.lo / other.hi, self.hi / other.lo).probability()

    def probability(self) -> Band:
        return Band(max(self.lo, Q(0)), min(self.hi, Q(1)))

    def scale(self, value: Q) -> Band:
        a, b = value * self.lo, value * self.hi
        return Band(min(a, b), max(a, b))

    def outward(self, factor: int) -> Band:
        return Band(lower(self.lo, factor), -lower(-self.hi, factor))

    def decimal(self, digits: int) -> list[str]:
        """Fixed decimal endpoints, with scientific notation for small numbers."""
        if self.hi == 0:
            return ["0", "0"]
        places = digits
        if self.hi < 1:
            rough = (
                (self.hi.denominator.bit_length() - self.hi.numerator.bit_length())
                * 30103
                // 100000
            )
            places += max(rough, 0)
        factor = 10**places
        rounded = self.outward(factor)

        def show(x: Q) -> str:
            scaled = int(factor * x)
            if places > 36:
                return f"{scaled}e-{places}"
            return f"{scaled // factor}.{scaled % factor:0{places}d}"

        return [show(rounded.lo), show(rounded.hi)]


ZERO = Band(Q(0), Q(0))
ONE = Band(Q(1), Q(1))


def exp_minus(x: Q, places: int) -> Band:
    """Enclose exp(-x) by argument reduction, Taylor bounds and squaring."""
    if x < 0:
        raise ValueError("Exposure must be nonnegative")
    if not x:
        return ONE
    halves = 0
    while x > 1:
        x /= 2
        halves += 1
    factor = 10 ** (places + halves + 3)
    term, value = Q(1), Q(0)
    n = 0
    while True:
        value += term
        n += 1
        term *= -x / n
        error = abs(term) * (n + 1) / n
        if error * factor <= 1:
            break
    result = Band(value - error, value + error).probability().outward(factor)
    for _ in range(halves):
        result = result.times(result).outward(factor)
    return result


def as_terms(terms: Expansion):
    """The coefficient c multiplies exp(-exposure) and all routing monomials."""
    return [
        {"counts": counts, "exposure": str(u), "coefficient": str(c)}
        for (counts, u), c in terms.items()
    ]


def analyze(data: Any, digits: int = 12, include_terms: bool = False) -> dict[str, Any]:
    """Average the candidate laws over their genome-wide posterior."""
    if digits < 1:
        raise ValueError("Specify a positive decimal precision")
    network, loci, models = parse(data)
    terms = [likelihood(network, locus) for locus in loci]
    priors = [model.prior for model in models]
    series = {}
    for m, model in enumerate(models):
        for i, locus in enumerate(loci):
            law = model.strata[locus.stratum]
            series[m, i, None, 0] = integrate(terms[i], law)
            for h in range(len(network.pulses)):
                for k in (1, 2):
                    series[m, i, h, k] = integrate(terms[i], law, h, k)

    target = Q(1, 10 ** (digits + 2))
    places = digits + 12
    while True:

        @cache
        def decay(u: Q, precision=places) -> Band:
            return exp_minus(u, precision)

        evidence = []
        weighted = {}
        values = {}
        for key, s in series.items():
            total = sum((decay(u).scale(c) for u, c in s.items()), ZERO)
            values[key] = total.probability()
        decay.cache_clear()
        for m, prior in enumerate(priors):
            entries = [values[m, i, None, 0] for i in range(len(loci))]
            prefix = [ONE.scale(prior)]
            for entry in entries:
                prefix.append(prefix[-1].times(entry))
            evidence.append(prefix[-1])
            suffix = ONE
            for i in reversed(range(len(loci))):
                # Exclude this locus before inserting its moment-weighted likelihood.
                outside = prefix[i].times(suffix)
                for h in range(len(network.pulses)):
                    for k in (1, 2):
                        weighted[m, i, h, k] = outside.times(values[m, i, h, k])
                suffix = entries[i].times(suffix)
        total = sum(evidence, ZERO).probability()
        if any(z.lo == 0 or z.hi - z.lo > target * z.lo for z in evidence):
            places *= 2
            continue
        post = [z.ratio(total) for z in evidence]
        moments = {}
        for i in range(len(loci)):
            for h in range(len(network.pulses)):
                for k in (1, 2):
                    moments[i, h, k] = sum(
                        (weighted[m, i, h, k] for m in range(len(models))), ZERO
                    ).ratio(total)
        if all(v.hi - v.lo <= target for v in moments.values()):
            break
        places *= 2

    result = {
        "pulse_order": network.pulses,
        "evidence": total.decimal(digits),
        "models": {},
        "loci": {},
    }
    for m, model in enumerate(models):
        result["models"][model.name] = {
            "likelihood": evidence[m].scale(1 / model.prior).decimal(digits),
            "posterior": post[m].decimal(digits),
        }
    for i, locus in enumerate(loci):
        pulses = {}
        for h, pulse in enumerate(network.pulses):
            mean, second = moments[i, h, 1], moments[i, h, 2]
            variance = Band(
                max(Q(0), second.lo - mean.hi**2), min(Q(1, 4), second.hi - mean.lo**2)
            )
            pulses[pulse] = {
                "mean": mean.decimal(digits),
                "second": second.decimal(digits),
                "variance": variance.decimal(digits),
            }
        entry = {
            "stratum": locus.stratum,
            "likelihoods": {
                model.name: values[m, i, None, 0].decimal(digits)
                for m, model in enumerate(models)
            },
            "posterior": pulses,
        }
        if include_terms:
            entry["terms"] = as_terms(terms[i])
        result["loci"][locus.name] = entry
    return result


def read_json(source: str) -> Any:
    """Read JSON numbers as exact rationals and reject duplicate keys."""

    def unique(fields: list[tuple[str, Any]]) -> dict[str, Any]:
        value = {}
        for key, item in fields:
            if key in value:
                raise ValueError(f"Repeated key {key}")
            value[key] = item
        return value

    return json.loads(source, parse_float=Q, object_pairs_hook=unique)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("--digits", type=int, default=12)
    parser.add_argument(
        "--terms", action="store_true", help="include the exact conditional expansion"
    )
    args = parser.parse_args()
    try:
        data = read_json(args.data.read_text())
        result = analyze(data, args.digits, args.terms)
    except (ValueError, TypeError, ArithmeticError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
