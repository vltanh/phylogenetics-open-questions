#!/usr/bin/env python3
"""Literal all-path check of same-distance stable and unstable progressive MSAs.

No dynamic-programming score recurrence is used. Every complete monotone path
is materialized, its aligned profile rows are built, and its cross-profile sum
of pairs is summed directly. Both profiles retain every preexisting column.
"""
from functools import lru_cache
from itertools import combinations
from collections import Counter
from pathlib import Path
import json


@lru_cache(None)
def paths(n, m):
    if n == m == 0:
        return ((),)
    result = []
    if n and m:
        result += [("D",) + tail for tail in paths(n - 1, m - 1)]
    if n:
        result += [("L",) + tail for tail in paths(n - 1, m)]
    if m:
        result += [("R",) + tail for tail in paths(n, m - 1)]
    return tuple(result)


def symbol_score(x, y):
    if x == y == "-":
        return 0
    if "-" in (x, y):
        return -1
    return int(x == y)


def materialize(p, q, path):
    rows = ["" for _ in p + q]
    i = j = 0
    for move in path:
        if move in ("D", "L"):
            left = [row[i] for _, row in p]
            i += 1
        else:
            left = ["-"] * len(p)
        if move in ("D", "R"):
            right = [row[j] for _, row in q]
            j += 1
        else:
            right = ["-"] * len(q)
        for k, x in enumerate(left + right):
            rows[k] += x
    assert i == len(p[0][1]) and j == len(q[0][1])
    score = sum(symbol_score(rows[a][k], rows[b][k])
                for a in range(len(p)) for b in range(len(p), len(p) + len(q))
                for k in range(len(path)))
    result = tuple(sorted((label, row) for (label, _), row in zip(p + q, rows)))
    return score, result


def unique_best(p, q):
    pp = paths(len(p[0][1]), len(q[0][1]))
    scored = [materialize(p, q, path) for path in pp]
    optimum = max(score for score, _ in scored)
    winners = [out for score, out in scored if score == optimum]
    assert len(winners) == 1, (p, q, optimum, len(winners))
    return winners[0], {"paths": len(pp), "maximum": optimum, "maximizing_paths": len(winners)}


def check_family(words):
    assert len(set(words)) == 3
    assert len({len(w) for w in words}) == 1
    assert len({tuple(sorted(Counter(w).items())) for w in words}) == 1
    examples = []
    for a, b in combinations(range(3), 2):
        c = 3 - a - b
        pair, first = unique_best(((a, words[a]),), ((b, words[b]),))
        final, second = unique_best(pair, ((c, words[c]),))
        examples.append({"first_pair": [a, b], "pair_alignment": pair,
                         "first_merge": first, "final_alignment": final,
                         "second_merge": second})
    return examples


def main():
    stable = ("AABBB", "ABABB", "ABBAB")
    unstable = ("AABBB", "ABABB", "BABBA")
    a, b = check_family(stable), check_family(unstable)
    assert len({tuple(x["final_alignment"]) for x in a}) == 1
    assert len({tuple(x["final_alignment"]) for x in b}) == 2
    assert b[0]["final_alignment"] == tuple(enumerate(unstable))
    assert b[2]["final_alignment"] == ((0, "-AABBB"), (1, "ABABB-"), (2, "-BABBA"))
    report = {"scoring": {"match": 1, "mismatch": 0, "residue_gap": -1, "gap_gap": 0},
              "profile_objective": "unnormalized sum of cross-profile symbol scores",
              "distance": "L1 distance between unigram count vectors (all zero)",
              "stable_sequences": stable, "unstable_sequences": unstable,
              "stable": a, "unstable": b,
              "total_paths_checked": sum(x[k]["paths"] for family in [a, b]
                  for x in family for k in ["first_merge", "second_merge"])}
    Path(__file__).with_name("profile-witness.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
