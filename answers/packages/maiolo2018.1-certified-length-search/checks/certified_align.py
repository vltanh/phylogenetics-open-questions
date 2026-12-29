#!/usr/bin/env python3
"""Exact-rational length-layer alignment with a certified suffix bound.

The common PIP factor exp(-rho*(2-d)) is omitted from every score and bound.
The implementation also accepts general nonnegative progressive-merge weights.
Only Python's standard library is required.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
import json
from math import factorial


@dataclass(frozen=True)
class Weights:
    pair: tuple[tuple[Q, ...], ...]
    left: tuple[Q, ...]
    right: tuple[Q, ...]

    def validate(self):
        m, n = len(self.left), len(self.right)
        if len(self.pair) != m or any(len(row) != n for row in self.pair):
            raise ValueError("Pair-weight dimensions do not match singleton weights")
        if any(v < 0 for row in self.pair for v in row) or any(
            v < 0 for v in self.left + self.right
        ):
            raise ValueError("Weights must be nonnegative")


def jc_pip(x: str, y: str, rho: Q, survival: Q, attenuation: Q) -> Weights:
    if not rho > 0 or not 0 < survival < 1 or not 0 < attenuation < 1:
        raise ValueError("Require rho>0 and survival, attenuation strictly between 0 and 1")
    if any(c not in "ACGT" for c in x + y):
        raise ValueError("Use the four DNA letters A,C,G,T")
    same = rho * survival * (1 + 3 * attenuation) / 16
    different = rho * survival * (1 - attenuation) / 16
    gap = rho * (1 - survival) / 4
    return Weights(tuple(tuple(same if a == b else different for b in y) for a in x),
                   (gap,) * len(x), (gap,) * len(y))


def suffix_products(w: Weights) -> list[list[Q]]:
    """D[i,j] is the exact maximum raw product of any suffix alignment."""
    m, n = len(w.left), len(w.right)
    d = [[Q(0) for _ in range(n + 1)] for _ in range(m + 1)]
    d[m][n] = Q(1)
    for i in range(m, -1, -1):
        for j in range(n, -1, -1):
            if (i, j) == (m, n):
                continue
            choices = []
            if i < m and j < n:
                choices.append(w.pair[i][j] * d[i + 1][j + 1])
            if i < m:
                choices.append(w.left[i] * d[i + 1][j])
            if j < n:
                choices.append(w.right[j] * d[i][j + 1])
            d[i][j] = max(choices)
    return d


def solve(w: Weights, *, certified: bool = True, preserve_all: bool = False) -> dict:
    """Maximize product(column intensity)/alignment_length! exactly.

    The forward layers roll in O((m+1)*(n+1)) space. Backpointers for one
    output alignment can use O((m+1)*(n+1)*(m+n+1)) space, as in the baseline
    DP. The suffix certificate adds O((m+1)*(n+1)) space and work per layer
    after one preprocessing pass of that size, including empty inputs.
    """
    w.validate()
    m, n = len(w.left), len(w.right)
    d = suffix_products(w)
    facts = [factorial(k) for k in range(m + n + 1)]
    layer = {(0, 0): Q(1)}
    parents = {}
    profile, bounds = {}, {}
    best, best_k = None, None
    stopped, certificate = m + n, False
    states = 0

    for k in range(m + n + 1):
        states += len(layer)
        if (m, n) in layer:
            profile[k] = layer[m, n]
            if best is None or layer[m, n] > best:
                best, best_k = layer[m, n], k
        bound = Q(0)
        for (i, j), prefix in layer.items():
            if (i, j) == (m, n):
                continue
            minimum = max(m - i, n - j)
            candidate = prefix * d[i][j] * Q(facts[k], facts[k + minimum])
            bound = max(bound, candidate)
        bounds[k] = bound
        passes = best is not None and (bound < best if preserve_all else bound <= best)
        if certified and passes:
            stopped, certificate = k, True
            break
        if k == m + n:
            break
        nxt = {}
        for (i, j), value in layer.items():
            choices = []
            if i < m and j < n:
                choices.append((i + 1, j + 1, "M", w.pair[i][j]))
            if i < m:
                choices.append((i + 1, j, "X", w.left[i]))
            if j < n:
                choices.append((i, j + 1, "Y", w.right[j]))
            for ni, nj, step, weight in choices:
                score = value * weight / (k + 1)
                if (ni, nj) not in nxt or score > nxt[ni, nj]:
                    nxt[ni, nj] = score
                    parents[ni, nj, k + 1] = (i, j, step)
        layer = nxt

    assert best is not None and best_k is not None
    path = []
    i, j, k = m, n, best_k
    while k:
        i, j, step = parents[i, j, k]
        path.append(step)
        k -= 1
    path.reverse()
    return {"score": best, "length": best_k, "path": "".join(path),
            "processed_through": stopped, "certificate": certificate,
            "states": states, "profile": profile, "bounds": bounds}


def render_alignment(x: str, y: str, path: str) -> tuple[str, str]:
    i = j = 0
    a, b = [], []
    for step in path:
        a.append(x[i] if step in "MX" else "-")
        b.append(y[j] if step in "MY" else "-")
        i += step in "MX"
        j += step in "MY"
    assert i == len(x) and j == len(y)
    return "".join(a), "".join(b)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x")
    parser.add_argument("y")
    parser.add_argument("--rho", default="8/43")
    parser.add_argument("--survival", default="1/2")
    parser.add_argument("--attenuation", default="39/43")
    parser.add_argument("--full", action="store_true", help="Compute every length layer")
    parser.add_argument("--preserve-all", action="store_true",
                        help="Require strict pruning; output still traces one optimum")
    args = parser.parse_args()
    w = jc_pip(args.x, args.y, Q(args.rho), Q(args.survival), Q(args.attenuation))
    result = solve(w, certified=not args.full, preserve_all=args.preserve_all)
    result["alignment"] = render_alignment(args.x, args.y, result["path"])
    result["score_convention"] = "PIP common exponential factor omitted"
    print(json.dumps(result, default=str, indent=2))


if __name__ == "__main__":
    main()
