"""Exact expected Sackin recurrences for finite-type and direct-child rate models."""

import argparse
from collections import defaultdict
from fractions import Fraction as Q
import json
from pathlib import Path


def typed_expectations(rates, daughters, leaf_count, start=0):
    """Return weighted type-depth totals and state masses at every size.

    daughters[i] is an iterable of (left_type, right_type, probability) triples.
    The output at index n is a map count vector -> (mass, weighted depth vector).
    """
    rates = tuple(map(Q, rates))
    d = len(rates)
    if not d or any(rate <= 0 for rate in rates) or not 0 <= start < d:
        raise ValueError("Use positive rates and a valid starting type")
    if leaf_count < 1:
        raise ValueError("Need a positive leaf count")
    law = [tuple((j, k, Q(p)) for j, k, p in row) for row in daughters]
    if len(law) != d or any(sum(p for j, k, p in row) != 1 for row in law):
        raise ValueError("Provide one normalized daughter distribution per type")
    if any(not 0 <= j < d or not 0 <= k < d or p < 0 for row in law for j, k, p in row):
        raise ValueError("Daughter types and probabilities must be valid")
    root = tuple(int(i == start) for i in range(d))
    states = {root: (Q(1), (Q(0),) * d)}
    yield states
    for _ in range(1, leaf_count):
        mass_next = defaultdict(Q)
        depth_next = defaultdict(lambda: [Q(0)] * d)
        for counts, (mass, score) in states.items():
            denominator = sum(rate * count for rate, count in zip(rates, counts))
            for i, count in enumerate(counts):
                if not count:
                    continue
                choose = rates[i] * count / denominator
                selected_depth = score[i] / count
                for j, k, p in law[i]:
                    if not p:
                        continue
                    weight = choose * p
                    out = list(counts)
                    out[i] -= 1
                    out[j] += 1
                    out[k] += 1
                    key = tuple(out)
                    mass_next[key] += weight * mass
                    totals = depth_next[key]
                    for z in range(d):
                        totals[z] += weight * score[z]
                    totals[i] -= weight * selected_depth
                    totals[j] += weight * (selected_depth + mass)
                    totals[k] += weight * (selected_depth + mass)
        states = {c: (mass, tuple(depth_next[c])) for c, mass in mass_next.items()}
        yield states


def sackin_mean(states):
    return sum(sum(depth) for _, depth in states.values())


def dco_expectations(left_rate, right_rate, leaf_count):
    """Yield (expected Sackin, mean recent-daughter depth), with rates relative to one."""
    left_rate, right_rate = map(Q, (left_rate, right_rate))
    if min(left_rate, right_rate) <= 0 or leaf_count < 1:
        raise ValueError("Use positive rates and leaf count")
    yield Q(0), Q(0)
    if leaf_count == 1:
        return
    s, recent = Q(2), Q(1)
    a = left_rate + right_rate - 2
    yield s, recent
    for n in range(2, leaf_count):
        selected_depth = (s + a * recent) / (n + a)
        s, recent = s + selected_depth + 2, selected_depth + 1
        yield s, recent


def dco_correction_bracket(left_rate, right_rate, cutoff):
    """Bracket the per-leaf correction to the Yule mean using exact arithmetic."""
    a = Q(left_rate) + Q(right_rate) - 2
    if cutoff < max(2, 4 * abs(a)):
        raise ValueError("Cutoff must be at least max(2, 4|left + right - 2|)")
    s, recent = list(dco_expectations(left_rate, right_rate, cutoff))[-1]
    equal = 2 * (sum(Q(1, t) for t in range(1, cutoff + 1)) - 1)
    correction = s / cutoff - equal
    envelope = max(2, abs(recent - s / cutoff))
    tail = 2 * abs(a) * envelope / cutoff
    return correction - tail, correction + tail


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("leaves", type=int)
    args = parser.parse_args()
    data = json.loads(args.model.read_text())
    if "dco_rates" in data:
        output = ((n, s) for n, (s, _) in enumerate(
            dco_expectations(*data["dco_rates"], args.leaves), start=1))
    else:
        output = ((n, sackin_mean(state)) for n, state in enumerate(
            typed_expectations(data["rates"], data["daughters"], args.leaves,
                               data.get("start", 0)), start=1))
    for n, score in output:
        print(f"{n}\t{score}")


if __name__ == "__main__":
    main()
