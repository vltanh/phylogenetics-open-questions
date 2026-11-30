#!/usr/bin/env python3
"""Exact occurrence-cloning reduction for NJMerge compatibility.

Input is a JSON list of quartets [a,b,c,d], denoting ab|cd. Taxa must
be JSON strings. This implementation uses only the Python standard library.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
from itertools import combinations
import json


def side_separated(q, r):
    return any(set(s).isdisjoint(t) for s in (q[:2], q[2:])
               for t in (r[:2], r[2:]))


def pairwise_ok(profile):
    return all(side_separated(q, r) for q, r in combinations(profile, 2))


def row_sums(active, matrix):
    return {x: sum((matrix[x, y] for y in active if y != x), F(0))
            for x in active}


def q_scores(active, matrix):
    rows = row_sums(active, matrix)
    return {(x, y): (len(active)-2)*matrix[x, y]-rows[x]-rows[y]
            for x, y in combinations(sorted(active), 2)}


def reduce_matrix(active, matrix, x, y, z):
    rest = sorted(set(active)-{x, y})
    out = {(i, j): matrix[i, j] for i in rest for j in rest if i != j}
    for i in rest:
        out[z, i] = out[i, z] = (matrix[x, i]+matrix[y, i]-matrix[x, y])/2
    return sorted(rest+[z]), out


def update_profile(profile, x, y, z):
    """Literal quartet-stage update. Both labels in one row is forbidden here."""
    assert all(not (x in q and y in q) for q in profile)
    return [tuple(z if a in (x, y) else a for a in q) for q in profile]


def clone_history(profile):
    assert profile and all(len(q) == 4 and len(set(q)) == 4 for q in profile)
    assert pairwise_ok(profile), "Input has a visibly incompatible pair."
    occurrences = {}
    for i, q in enumerate(profile):
        for j, a in enumerate(q):
            occurrences.setdefault(a, []).append(4*i+j)
    assert len(occurrences) >= 4
    active = list(range(4*len(profile)))
    original = [tuple(range(4*i, 4*i+4)) for i in range(len(profile))]
    current = original
    history = []
    representative = {}
    fresh = len(active)
    for a in sorted(occurrences):
        x = occurrences[a][0]
        for y in occurrences[a][1:]:
            history.append((tuple(active), x, y, fresh))
            current = update_profile(current, x, y, fresh)
            assert pairwise_ok(current)
            active = sorted((set(active)-{x, y}) | {fresh})
            x, fresh = fresh, fresh+1
        representative[a] = x
    assert current == [tuple(representative[a] for a in q) for q in profile]
    return original, history, active, representative


def force_history(history, terminal):
    """Integer inverse matrices, then a uniform strict-metric shift."""
    matrix = {(i, j): F(0) for i in terminal for j in terminal if i != j}
    bound = 1
    for active, x, y, z in reversed(history):
        assert len(active) >= 5
        rest = sorted(set(active)-{x, y})
        assert set(rest+[z]) == {i for pair in matrix for i in pair}
        bound = max(F(1), *(abs(v) for v in matrix.values()))
        magnitude = 8*len(active)*bound
        expanded = {(i, j): matrix[i, j] for i in rest for j in rest if i != j}
        expanded[x, y] = expanded[y, x] = -magnitude
        for i in rest:
            expanded[x, i] = expanded[i, x] = matrix[z, i]
            expanded[y, i] = expanded[i, y] = matrix[z, i]
        matrix = expanded
    bound = max(F(1), *(abs(v) for v in matrix.values()))
    shift = 3*bound+1
    return {ij: d+shift for ij, d in matrix.items()}, bound, shift


def check_metric(active, matrix):
    for x, y in combinations(active, 2):
        assert matrix[x, y] == matrix[y, x] > 0
    for x, y, z in combinations(active, 3):
        a, b, c = matrix[x, y], matrix[x, z], matrix[y, z]
        assert a+b > c and a+c > b and b+c > a


def build(profile):
    initial, history, terminal, representatives = clone_history(profile)
    matrix, bound, shift = force_history(history, terminal)
    return initial, history, terminal, representatives, matrix, bound, shift


def replay(profile, artifact):
    initial, history, terminal, representatives, original, bound, shift = artifact
    active = list(range(4*len(profile)))
    check_metric(active, original)
    matrix, current = original.copy(), initial
    minimum_gaps = []
    for expected, x, y, z in history:
        assert tuple(active) == expected
        scores = q_scores(active, matrix)
        target = tuple(sorted((x, y)))
        gap = min(score-scores[target] for pair, score in scores.items() if pair != target)
        assert gap > 0, (target, gap)
        minimum_gaps.append(gap)
        current = update_profile(current, x, y, z)
        assert pairwise_ok(current)
        active, matrix = reduce_matrix(active, matrix, x, y, z)
    assert active == terminal
    inverse = {v: k for k, v in representatives.items()}
    assert [tuple(inverse[x] for x in q) for q in current] == list(map(tuple, profile))
    return minimum_gaps


def serializable(profile, artifact):
    initial, history, terminal, reps, matrix, bound, shift = artifact
    active = list(range(4*len(profile)))
    return {
        "source_quartets": profile,
        "initial_quartets": initial,
        "initial_labels": active,
        "metric": [[str(matrix[x, y]) if x != y else "0" for y in active] for x in active],
        "history": [{"x": x, "y": y, "z": z} for _, x, y, z in history],
        "terminal_labels": terminal,
        "taxon_representatives": reps,
        "temporary_bound": str(bound),
        "uniform_shift": str(shift),
        "max_metric_integer_bits": max(int(d).bit_length() for d in matrix.values()),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON list of ordered quartets ab|cd")
    parser.add_argument("--output", help="write explicit metric and merge schedule")
    args = parser.parse_args()
    with open(args.input) as handle:
        profile = json.load(handle)
    if not pairwise_ok(profile):
        raise SystemExit("Incompatible pair detected; the source is already a NO instance.")
    artifact = build(profile)
    gaps = replay(profile, artifact)
    result = serializable(profile, artifact)
    if args.output:
        with open(args.output, "w") as handle:
            json.dump(result, handle, indent=2)
            handle.write("\n")
    print(json.dumps({"quartets": len(profile), "initial_taxa": 4*len(profile),
                      "terminal_taxa": len(artifact[2]), "forced_steps": len(gaps),
                      "strict_metric": True, "all_Q_minima_unique": True,
                      "max_metric_integer_bits": result["max_metric_integer_bits"]}, indent=2))


if __name__ == "__main__":
    main()
