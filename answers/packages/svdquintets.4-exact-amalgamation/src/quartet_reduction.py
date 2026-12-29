#!/usr/bin/env python3
"""Exact quartet representation of one five-taxon quintet score table."""
from __future__ import annotations

import argparse
from fractions import Fraction as F
import json
from pathlib import Path


def quintets():
    result = []
    for c in range(5):
        rest = sorted(set(range(5)) - {c})
        for partner in rest[1:]:
            left = (rest[0], partner)
            right = tuple(x for x in rest if x not in left)
            result.append((left, c, right))
    return result


def restriction(q, missing):
    left, center, right = q
    if missing == center:
        pair1, pair2 = left, right
    elif missing in left:
        pair1, pair2 = tuple(sorted((set(left) - {missing}) | {center})), right
    else:
        pair1, pair2 = left, tuple(sorted((set(right) - {missing}) | {center}))
    return tuple(sorted((pair1, pair2)))


def incidence():
    qs = quintets()
    return [[int(restriction(q, p[1]) == tuple(sorted((p[0], p[2])))) for p in qs]
            for q in qs]


def transfer(a):
    return [sum((F(x) * y for x, y in zip(row, a)), F(0)) for row in incidence()]


def represent(values):
    if len(values) != 15 or any(isinstance(x, (bool, float)) for x in values):
        raise ValueError("Exactly 15 integer or rational-string entries are required.")
    w = list(map(F, values))
    sums = [sum(w[3*c:3*c+3], F(0)) for c in range(5)]
    result = {"center_sums": list(map(str, sums)), "representable": len(set(sums)) == 1}
    if not result["representable"]:
        result["reason"] = "The five center-block sums are not equal."
        return result
    aw = transfer(w)
    a = [(x - 2*y) / 3 - 4*sums[0] / 15 for x, y in zip(aw, w)]
    assert transfer(a) == w
    shifts = [-min(a[3*c:3*c+3]) for c in range(5)]
    nonnegative = [x + shifts[i//3] for i, x in enumerate(a)]
    offset = sum(shifts, F(0))
    assert min(nonnegative) >= 0 and transfer(nonnegative) == [x + offset for x in w]
    result.update(quartet_weights=list(map(str, a)),
                  nonnegative_quartet_weights=list(map(str, nonnegative)),
                  common_score_offset=str(offset))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON array of 15 scores in canonical order")
    args = parser.parse_args()
    print(json.dumps(represent(json.loads(args.input.read_text())), indent=2))


if __name__ == "__main__":
    main()
