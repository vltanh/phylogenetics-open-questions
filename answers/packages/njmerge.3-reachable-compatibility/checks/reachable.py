#!/usr/bin/env python3
"""NJMerge compatibility reduction, exact quartet test and Q-ordered construction.

Quartets [a,b,c,d] denote ab|cd. The NJ mode accepts an initial quartet
profile, leaf names and distance matrix as in example-certificate.json. This implementation uses only the Python standard library.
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


def validate_rows(profile):
    if not isinstance(profile, (tuple, list)):
        raise ValueError("expected a list of quartets")
    for q in profile:
        if (not isinstance(q, (list, tuple)) or len(q) != 4 or
                not all(type(x) in (int, str) for x in q) or len(set(q)) != 4):
            raise ValueError("every row must give four distinct string or integer identifiers")


def residual(profile):
    """Remove all rows of a label whose surviving occurrences have a fixed mate."""
    incident = {}
    multiplicity = {}
    for i, row in enumerate(profile):
        for slot, label in enumerate(row):
            incident.setdefault(label, set()).add(i)
            counts = multiplicity.setdefault(label, {})
            mate = row[slot ^ 1]
            counts[mate] = counts.get(mate, 0) + 1
    todo = [x for x in incident if len(multiplicity[x]) == 1]
    active = set(range(len(profile)))
    while todo:
        x = todo.pop()
        for i in tuple(incident[x]):
            active.remove(i)
            row = profile[i]
            for slot, label in enumerate(row):
                incident[label].remove(i)
                counts = multiplicity[label]
                mate = row[slot ^ 1]
                counts[mate] -= 1
                if counts[mate] == 0:
                    del counts[mate]
                    if len(counts) == 1:
                        todo.append(label)
    return [profile[i] for i in active]


def exact_compatible(profile):
    """Decide the quartet profile, including empty and disconnected inputs."""
    validate_rows(profile)
    core = residual(profile)
    if not core:
        return True
    bit = {}
    masks = []
    for a, b, c, d in core:
        for x in (a, b, c, d):
            if x not in bit:
                bit[x] = 1 << len(bit)
        l, r = bit[a] | bit[b], bit[c] | bit[d]
        masks.append((l, r, l | r))

    def split_ok(S, A, B):
        for l, r, both in masks:
            if (S & both).bit_count() < 3:
                continue
            a, b = A & both, B & both
            if a.bit_count() >= 3 or b.bit_count() >= 3 or a in (l, r) or b in (l, r):
                continue
            return False
        return True

    feasible = {b: True for b in bit.values()}

    def solve(S):
        if S in feasible:
            return feasible[S]
        # One side omits the lowest bit, so symmetric splits are tested once.
        rest = S & (S - 1)
        A = rest
        while A:
            B = S ^ A
            if split_ok(S, A, B) and solve(A) and solve(B):
                feasible[S] = True
                return True
            A = (A - 1) & rest
        feasible[S] = False
        return False

    return solve((1 << len(bit)) - 1)


def proposal(profile, x, y, z):
    """Return the compatible reduced profile, or None to reject the proposed pair."""
    if x == y or z in (x, y) or any(z in q for q in profile):
        raise ValueError("the proposed pair must be distinct and the replacement fresh")
    updated = []
    for q in profile:
        if x in q and y in q:
            if (x in q[:2]) != (y in q[:2]):
                return None
            continue
        updated.append(tuple(z if a in (x, y) else a for a in q))
    return updated if exact_compatible(updated) else None


def exact_njmerge(data):
    """Scan NJ proposals in Q order on a quartet encoding of the constraints."""
    labels = data["initial_labels"]
    rows = data["initial_quartets"]
    validate_rows(rows)
    if (not labels or not all(type(a) in (int, str) for a in labels)
            or len(set(labels)) != len(labels)):
        raise ValueError("expected distinct initial labels")
    index = {x: i for i, x in enumerate(labels)}
    if any(x not in index for q in rows for x in q):
        raise ValueError("unknown label in constraint")
    profile = [tuple(index[x] for x in q) for q in rows]
    n = len(labels)
    active = list(range(n))
    raw = data["metric"]
    if len(raw) != n or any(len(row) != n for row in raw):
        raise ValueError("wrong distance matrix dimension")
    if any(F(raw[i][i]) for i in active):
        raise ValueError("nonzero diagonal")
    matrix = {(i, j): F(raw[i][j]) for i in active for j in active if i != j}
    if any(v < 0 or matrix[j, i] != v for (i, j), v in matrix.items()):
        raise ValueError("expected a symmetric nonnegative matrix")
    if not exact_compatible(profile):
        return {"compatible": False}
    joins = []
    rejected = 0
    while len(active) > 1:
        scores = q_scores(active, matrix)
        z = n + len(joins)
        for x, y in sorted(scores, key=lambda pair: (scores[pair], pair)):
            candidate = proposal(profile, x, y, z)
            if candidate is None:
                rejected += 1
                continue
            joins.append({"x": x, "y": y, "z": z})
            profile = candidate
            active, matrix = reduce_matrix(active, matrix, x, y, z)
            break
        else:
            raise AssertionError("compatible profile has no feasible pair")
    return {"compatible": True, "leaves": labels, "joins": joins,
            "rejected_proposals": rejected, "root": active[0]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON list of ordered quartets ab|cd")
    parser.add_argument("--output", help="write explicit metric and merge schedule")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--exact", action="store_true", help="test exact compatibility")
    mode.add_argument("--nj", action="store_true", help="run the exact NJMerge rule")
    args = parser.parse_args()
    with open(args.input) as handle:
        profile = json.load(handle)
    if args.nj or args.exact:
        result = exact_njmerge(profile) if args.nj else {"compatible": exact_compatible(profile)}
        text = json.dumps(result, indent=2)
        if args.output:
            with open(args.output, "w") as out:
                print(text, file=out)
        print(text)
        return
    validate_rows(profile)
    if not profile or not all(isinstance(x, str) for q in profile for x in q):
        raise ValueError("the certificate requires a nonempty profile of string labels")
    if not pairwise_ok(profile):
        raise SystemExit("Incompatible pair detected.")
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
