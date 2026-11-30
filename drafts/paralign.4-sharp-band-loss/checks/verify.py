#!/usr/bin/env python3
"""Independent integer checks; no Lean compiler or proof evaluator is invoked."""
from __future__ import annotations

import json
from pathlib import Path

from solver import affine_local, best_translated_dp, family, family_dp, witness


def enumerate_paths(R: int, k: int) -> tuple[list[int], int]:
    """Enumerate literal paths from every local start; no dynamic programming."""
    x, y = family(R, k)
    n, m = len(x), len(y)
    best_by_span = [0] * (n + m + 1)
    count = 0

    def visit(i: int, j: int, previous: str, score: int, lo: int, hi: int) -> None:
        nonlocal count
        count += 1
        best_by_span[hi - lo] = max(best_by_span[hi - lo], score)
        if i < n and j < m:
            d = j - i
            visit(i + 1, j + 1, "M", score + (1 if x[i] == y[j] else -R),
                  min(lo, d), max(hi, d))
        if i < n:
            d = j - i - 1
            visit(i + 1, j, "D", score - (1 if previous == "D" else R - 1),
                  min(lo, d), max(hi, d))
        if j < m:
            d = j - i + 1
            visit(i, j + 1, "I", score - (1 if previous == "I" else R - 1),
                  min(lo, d), max(hi, d))

    for i in range(n + 1):
        for j in range(m + 1):
            visit(i, j, "M", 0, j - i, j - i)
    for i in range(1, len(best_by_span)):
        best_by_span[i] = max(best_by_span[i], best_by_span[i - 1])
    return best_by_span, count


def check_potentials() -> int:
    count = 0
    for R in range(2, 17):
        for b in range(4):
            for q in range(R + 1):
                for i in range(4):
                    for mode in "MDI":
                        y = (R + 1) * b + q
                        f = 0 if mode == "I" else q
                        old = (b + f, y - i + f)
                        for op in "MDI":
                            ni = i + (op != "I")
                            nj = y + (op != "D")
                            nb, nq = divmod(nj, R + 1)
                            nf = 0 if op == "I" else nq
                            new = (nb + nf, nj - ni + nf)
                            cost = (1 if q < R else -R) if op == "M" else (
                                -1 if mode == op else 1 - R)
                            assert cost <= new[0] - old[0]
                            assert cost <= new[1] - old[1]
                            count += 1
    return count


def check_witness(R: int, k: int, w: int) -> None:
    obj = witness(R, k, w)
    x, y = family(R, k)
    i = j = score = 0
    previous = "M"
    for op in obj["operations"]:
        if op == "M":
            score += 1 if x[i] == y[j] else -R
            i += 1
            j += 1
        elif op == "I":
            score -= 1 if previous == "I" else R - 1
            j += 1
        else:
            raise AssertionError("unexpected witness operation")
        previous = op
        assert 0 <= j - i <= w
        assert i <= len(x) and j <= len(y)
    assert score == obj["band_score"]
    assert [i, j] == obj["end"]


def main() -> None:
    result = {"full_dp_cases": 0, "translated_band_cases": 0,
              "target_inversions": 0, "witness_cases": 0,
              "enumerated_paths": 0, "exhaustive_path_instances": 0}
    # Every translation is checked, not just the attaining band [0,w].
    for R in range(2, 8):
        for k in range(1, 9):
            full = family_dp(R, k)
            assert full == R + k - 1
            result["full_dp_cases"] += 1
            for w in range(2 * k + 1):
                actual, _ = best_translated_dp(R, k, w)
                assert actual == R + min(w, k - 1), (R, k, w, actual)
                result["translated_band_cases"] += 1
                check_witness(R, k, w)
                result["witness_cases"] += 1
                for target in range(full + 1):
                    assert (actual >= target) == (w >= max(0, target - R))
                    result["target_inversions"] += 1
    for R, k in [(2, 1), (3, 1), (2, 2), (3, 2)]:
        scores, count = enumerate_paths(R, k)
        for w, score in enumerate(scores):
            assert score == R + min(w, k - 1)
        result["enumerated_paths"] += count
        result["exhaustive_path_instances"] += 1
    result["potential_edges"] = check_potentials()
    # Non-family sanity checks exercise local starts and affine gap conventions.
    assert affine_local("CCAAA", "AAACC", match=2, mismatch=-5,
                        opening=3, extension=1) == 6
    assert affine_local("AAAA", "AACCAA", match=2, mismatch=-5,
                        opening=2, extension=1) == 5
    for R in range(2, 8):
        for w in range(20):
            for N in range(1, 20):
                k = N * (w + R) + 1
                assert N * (R + min(w, k - 1)) < R + k - 1
    result["reciprocal_cases"] = 6 * 20 * 19
    out = Path(__file__).with_name("results.json")
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
