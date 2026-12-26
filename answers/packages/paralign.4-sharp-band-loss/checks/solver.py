#!/usr/bin/env python3
"""Exact reference computations for the diagonal-band obstruction.

The Smith-Waterman implementation is deliberately conventional.  It does not
use the closed-form theorem or its potentials.  Scores are arbitrary integers.
The band contains vertices lo <= j-i <= hi, including alignment endpoints.
"""
from __future__ import annotations

import argparse
import json


def affine_local(x: str, y: str, *, match: int, mismatch: int,
                 opening: int, extension: int,
                 lo: int | None = None, hi: int | None = None) -> int:
    if opening < 0 or extension < 0:
        raise ValueError("gap penalties must be nonnegative")
    if (lo is None) != (hi is None):
        raise ValueError("both band bounds are required")
    # A sentinel below the score of any possible path in this finite grid.
    scale = max(abs(match), abs(mismatch), opening, extension, 1)
    neg = -10 * (len(x) + len(y) + 1) * scale
    m, n = len(x), len(y)
    h = [[neg] * (n + 1) for _ in range(m + 1)]
    dx = [[neg] * (n + 1) for _ in range(m + 1)]
    dy = [[neg] * (n + 1) for _ in range(m + 1)]
    best = 0
    for i in range(m + 1):
        for j in range(n + 1):
            if lo is not None and not lo <= j - i <= hi:
                continue
            pair = neg
            if i and j:
                pair = h[i - 1][j - 1] + (match if x[i - 1] == y[j - 1] else mismatch)
            if i:
                dx[i][j] = max(h[i - 1][j] - opening,
                               dx[i - 1][j] - extension)
            if j:
                dy[i][j] = max(h[i][j - 1] - opening,
                               dy[i][j - 1] - extension)
            h[i][j] = max(0, pair, dx[i][j], dy[i][j])
            best = max(best, h[i][j])
    return best


def family(R: int, k: int) -> tuple[str, str]:
    if R < 2 or k < 1:
        raise ValueError("require R >= 2 and k >= 1")
    return "A" * (R * k), ("A" * R + "C") * k


def family_dp(R: int, k: int, lo: int | None = None,
              hi: int | None = None) -> int:
    x, y = family(R, k)
    return affine_local(x, y, match=1, mismatch=-R,
                        opening=R - 1, extension=1, lo=lo, hi=hi)


def best_translated_dp(R: int, k: int, w: int) -> tuple[int, int]:
    if w < 0:
        raise ValueError("span must be nonnegative")
    x, y = family(R, k)
    candidates = ((family_dp(R, k, lo, lo + w), lo)
                  for lo in range(-len(x) - w, len(y) + 1))
    return max(candidates)


def witness(R: int, k: int, w: int) -> dict:
    family(R, k)
    if w < 0:
        raise ValueError("span must be nonnegative")
    t = min(w, k - 1)
    operations = "M" * R + ("I" + "M" * R) * t
    return {"R": R, "k": k, "span": w, "diagonal_count": w + 1,
            "full_score": R + k - 1, "band_score": R + t,
            "start": [0, 0], "end": [R * (t + 1), (R + 1) * t + R],
            "band": [0, w], "operations": operations}


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--blocks", type=int, default=10)
    p.add_argument("--block-length", type=int, default=3)
    p.add_argument("--span", type=int, default=2)
    p.add_argument("--target", type=int)
    p.add_argument("--verify-dp", action="store_true")
    a = p.parse_args()
    ans = witness(a.block_length, a.blocks, a.span)
    if a.target is not None:
        if not 0 <= a.target <= ans["full_score"]:
            p.error("target must lie between zero and the full optimum")
        ans["target"] = a.target
        ans["minimum_span"] = max(0, a.target - a.block_length)
    if a.verify_dp:
        ans["full_dp"] = family_dp(a.block_length, a.blocks)
        ans["best_translated_dp"], ans["one_best_translation"] = best_translated_dp(
            a.block_length, a.blocks, a.span)
        assert ans["full_dp"] == ans["full_score"]
        assert ans["best_translated_dp"] == ans["band_score"]
    print(json.dumps(ans, indent=2))


if __name__ == "__main__":
    main()
