"""Exact finite-block support certificates for a supplied finite emission library.

Supply the library and an explicit bound on the probability of a switch.
"""

from __future__ import annotations

import argparse
import itertools
import json
from fractions import Fraction as Q
from pathlib import Path


def validate_library(rows):
    rows = [tuple(Q(x) for x in row) for row in rows]
    if not rows or not rows[0]:
        raise ValueError("The library and alphabet must be nonempty")
    if any(len(row) != len(rows[0]) for row in rows):
        raise ValueError("All rows must use the same alphabet")
    if any(min(row) < 0 or sum(row) != 1 for row in rows):
        raise ValueError("Each row must be a probability vector")
    if len(set(rows)) != len(rows):
        raise ValueError("Distinct emission laws are required. Merge equal rows")
    return rows


def product(xs):
    ans = Q(1)
    for x in xs:
        ans *= x
    return ans


def certificate(rows, target):
    rows = validate_library(rows)
    if not 0 <= target < len(rows):
        raise ValueError("Target outside library")
    rivals = [j for j in range(len(rows)) if j != target]
    factors, characters, gaps = [], [], []
    for rival in rivals:
        a = max(
            range(len(rows[0])), key=lambda x: abs(rows[target][x] - rows[rival][x])
        )
        gap = rows[target][a] - rows[rival][a]
        assert gap
        characters.append(a)
        gaps.append(gap)
        factors.append(
            tuple((Q(x == a) - rows[rival][a]) / gap for x in range(len(rows[0])))
        )
    bound = product(Q(1) / abs(gap) for gap in gaps)
    return {
        "target": target,
        "rivals": rivals,
        "characters": characters,
        "gaps": gaps,
        "factors": factors,
        "B": bound,
        "L": len(rivals),
    }


def score(cert, word):
    if len(word) != cert["L"]:
        raise ValueError("Wrong block length")
    if any(a < 0 or a >= len(f) for f, a in zip(cert["factors"], word)):
        raise ValueError("Observed symbol outside the supplied alphabet")
    return product(f[a] for f, a in zip(cert["factors"], word))


def conditional_score(rows, cert, labels):
    return product(
        sum(q * f for q, f in zip(rows[label], factor))
        for label, factor in zip(labels, cert["factors"])
    )


def hypercube_transition(probabilities):
    p = [Q(x) for x in probabilities]
    if any(x < 0 or x > 1 for x in p):
        raise ValueError("Switch probabilities must lie in [0,1]")
    states = list(itertools.product((0, 1), repeat=len(p)))
    matrix = [
        [
            product(pv if av != bv else 1 - pv for av, bv, pv in zip(a, b, p))
            for b in states
        ]
        for a in states
    ]
    assert all(sum(row) == 1 for row in matrix)
    return states, matrix


def hmm_score(rows, cert, labels, probabilities):
    """Evaluate E[product score] without enumerating observed words."""
    states, transition = hypercube_transition(probabilities)
    if len(labels) != len(states):
        raise ValueError("One emission label per parent-choice state is required")
    if not cert["factors"]:
        return Q(1)
    values = [Q(1, len(states)) for _ in states]
    for i, factor in enumerate(cert["factors"]):
        if i:
            values = [
                sum(values[a] * transition[a][b] for a in range(len(states)))
                for b in range(len(states))
            ]
        values = [
            v * sum(q * f for q, f in zip(rows[label], factor))
            for v, label in zip(values, labels)
        ]
    return sum(values)


def hmm_word_probability(rows, labels, probabilities, word):
    states, transition = hypercube_transition(probabilities)
    values = [Q(1, len(states)) for _ in states]
    for i, a in enumerate(word):
        if i:
            values = [
                sum(values[j] * transition[j][k] for j in range(len(states)))
                for k in range(len(states))
            ]
        values = [v * rows[label][a] for v, label in zip(values, labels)]
    return sum(values)


def recover_from_distribution(rows, block_distribution, R, switch_budget, l1_error=0):
    """Return certified support if every target's error budget passes.

    l1_error is a supplied deterministic bound on the error of the whole block
    law. This function does not infer a confidence bound from one alignment.
    """
    rows = validate_library(rows)
    if type(R) is not int or R < 0:
        raise ValueError("Expected a nonnegative integer reticulation bound")
    q, error, m = Q(switch_budget), Q(l1_error), Q(1, 2**R)
    if q < 0 or error < 0:
        raise ValueError("Error budgets must be nonnegative")
    values = [Q(v) for v in block_distribution.values()]
    if abs(sum(values) - 1) > error or sum(-v for v in values if v < 0) > error:
        raise ValueError("Block mass contradicts the stated error bound")
    result = []
    for t in range(len(rows)):
        cert = certificate(rows, t)
        a = sum(
            Q(prob) * score(cert, tuple(map(int, word.split(","))) if word else ())
            for word, prob in block_distribution.items()
        )
        budget = (cert["B"] + 1) * q + cert["B"] * error
        if budget >= m / 2:
            raise ValueError(f"Target {t}: supplied error budget is too large")
        result.append(
            {
                "target": t,
                "score": str(a),
                "present": a > m / 2,
                "error_bound": str(budget),
                "threshold": str(m / 2),
            }
        )
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "input", type=Path, help="JSON with emission rows and reticulation_bound"
    )
    args = parser.parse_args()
    data = json.loads(args.input.read_text(), parse_float=str)
    rows = validate_library(data["emissions"])
    R = data["reticulation_bound"]
    if type(R) is not int or R < 0:
        raise ValueError("reticulation_bound must be nonnegative")
    m = Q(1, 2**R)
    certs = [certificate(rows, t) for t in range(len(rows))]
    output = {
        "block_length": len(rows) - 1,
        "minimum_initial_mass": str(m),
        "strict_total_switch_budget": str(min(m / (2 * (c["B"] + 1)) for c in certs)),
        "targets": [
            {
                k: [str(x) for x in v]
                if isinstance(v, list) and k == "gaps"
                else str(v)
                if isinstance(v, Q)
                else v
                for k, v in c.items()
                if k != "factors"
            }
            for c in certs
        ],
    }
    if "block_distribution" in data:
        output["recovery"] = recover_from_distribution(
            rows,
            data["block_distribution"],
            R,
            data["switch_budget"],
            data.get("l1_error", 0),
        )
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
