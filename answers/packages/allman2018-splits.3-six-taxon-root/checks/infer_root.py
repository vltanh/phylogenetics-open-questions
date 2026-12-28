#!/usr/bin/env python3
"""Exact nine-split root score; uncertainty is conditional on a supplied bound."""
from __future__ import annotations

import argparse
import json
from fractions import Fraction
from pathlib import Path

SPLITS = ("ab", "cd", "ef", "acd", "abc", "abe", "ce", "ae", "ac")
ROOTS = ("A=ab", "B=cd", "C=ef")
TOPOLOGIES = (
    "(((c,d),(e,f)),(a,b))",
    "(((e,f),(a,b)),(c,d))",
    "(((a,b),(c,d)),(e,f))",
)


def infer(data: dict[str, object], epsilon: Fraction | None = None) -> dict[str, object]:
    """Return exact scores and a certificate conditional on nine-coordinate error."""
    missing = sorted(set(SPLITS) - data.keys())
    if missing:
        raise ValueError("Missing split probabilities: " + ", ".join(missing))
    p = {key: Fraction(str(data[key])) for key in SPLITS}
    if any(value < 0 or value > 1 for value in p.values()):
        raise ValueError("Every split probability must lie in [0,1].")
    if epsilon is not None and epsilon < 0:
        raise ValueError("The error bound must be nonnegative.")
    q = (p["ab"], p["cd"], p["ef"])
    t = (p["acd"], p["abc"], p["abe"])
    r = (p["ce"], p["ae"], p["ac"])
    scores = tuple(-q[i] - 2 * t[i] + 2 * r[i] for i in range(3))
    ordered = sorted(range(3), key=lambda i: scores[i], reverse=True)
    winner, runner_up = ordered[:2]
    gap = scores[winner] - scores[runner_up]
    unique = gap > 0
    return {
        "scores": {ROOTS[i]: str(scores[i]) for i in range(3)},
        "winner": ROOTS[winner] if unique else None,
        "rooted_topology": TOPOLOGIES[winner] if unique else None,
        "gap": str(gap),
        "coordinate_error_bound": str(epsilon) if epsilon is not None else None,
        "certified_given_error_bound": (
            bool(unique and gap > 10 * epsilon) if epsilon is not None else None
        ),
        "assumptions": (
            "The three cherries are ab, cd, ef; the population follows one of "
            "the three rooted multispecies-coalescent models in the paper. "
            "A certificate additionally assumes that every supplied split "
            "frequency is within the supplied error bound of its population value."
        ),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON object with the nine named split probabilities")
    parser.add_argument("--epsilon", type=Fraction, help="simultaneous absolute error bound, e.g. 1/1000")
    args = parser.parse_args()
    try:
        data = json.loads(args.input.read_text(), parse_float=str, parse_int=str)
        if not isinstance(data, dict):
            raise ValueError("Input must be a JSON object.")
        print(json.dumps(infer(data, args.epsilon), indent=2))
    except (ValueError, ZeroDivisionError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
