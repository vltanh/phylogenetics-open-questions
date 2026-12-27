#!/usr/bin/env python3
"""Independent exact tree-distance checks and a numerical CLI smoke check."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from pathlib import Path

from weighted_maxz import score


@lru_cache(None)
def shapes(n):
    if n == 1:
        return (None,)
    return tuple((l, r) for k in range(1, n) for l in shapes(k) for r in shapes(n-k))


def instantiate(shape, weights, offset=0):
    if shape is None:
        return {"weight": weights[offset]}, offset+1
    left, following = instantiate(shape[0], weights, offset)
    right, end = instantiate(shape[1], weights, following)
    return {"left": left, "right": right, "a": offset % 4,
            "b": (following + 1) % 4}, end


def enumerate_paths(tree, prefix=()):
    if "weight" in tree:
        return [(prefix, tree["weight"])]
    return (enumerate_paths(tree["left"], prefix+((0, tree["a"]),)) +
            enumerate_paths(tree["right"], prefix+((1, tree["b"]),)))


def distance(p, q):
    at = 0
    while at < min(len(p), len(q)) and p[at] == q[at]:
        at += 1
    return sum(x[1] for x in p[at:]) + sum(x[1] for x in q[at:])


def exact_eval(tree, rate):
    if "weight" in tree:
        return tree["weight"], tree["weight"]**2
    al, vl = exact_eval(tree["left"], rate)
    ar, vr = exact_eval(tree["right"], rate)
    u, v = F(1, 2)**(rate*tree["a"])*al, F(1, 2)**(rate*tree["b"])*ar
    return u+v, vl+vr+2*u*v


def main():
    comparisons = cases = separated = clones = 0
    for n in range(1, 8):
        for shape in shapes(n):
            for style in range(3):
                raw = [1 if style == 0 else (i+1 if style == 1 else i % 2) for i in range(n)]
                if not sum(raw):
                    raw[0] = 1
                weights = [F(x, sum(raw)) for x in raw]
                tree, _ = instantiate(shape, weights)
                paths = enumerate_paths(tree)
                values = []
                for rate in (1, 2, 3):
                    literal = sum(w*v*F(1, 2)**(rate*distance(p, q))
                                  for p, w in paths for q, v in paths)
                    assert exact_eval(tree, rate)[1] == literal
                    assert literal > 0
                    values.append(literal)
                    comparisons += 1
                sep = any(w > 0 and v > 0 and distance(p, q) > 0
                          for p, w in paths for q, v in paths)
                if sep:
                    assert values[0] > values[1] > values[2]
                    separated += 1
                else:
                    assert values == [F(1)] * 3
                    clones += 1
                for c in product(range(-2, 3), repeat=3):
                    base = sum(x*x for x in c)
                    variance = sum(x*x*v for x, v in zip(c, values))
                    assert values[-1]*base <= variance <= values[0]*base
                cases += 1
    here = Path(__file__).resolve().parent
    result = score(json.loads((here / "example.json").read_text()))
    got = result["row_variance_multipliers"]
    assert abs(got[0]-3/4) < 1e-12 and abs(got[1]-5/8) < 1e-12
    assert all(abs(x-2/3) < 1e-12 for x in got[2:])
    assert result["fixed_rows_have_common_multiplier_numerically"] is False
    print(f"Passed {cases} exact weighted trees, {comparisons} literal pair-sum comparisons,")
    print(f"{separated} separated-support cases, {clones} clone-support cases,")
    print(f"{cases*125} spectral envelope certificates and the literal DNA CLI example.")


if __name__ == "__main__":
    main()
