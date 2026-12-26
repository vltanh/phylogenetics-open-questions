#!/usr/bin/env python3
"""Small reproducible sequence benchmark; it does not measure tree accuracy."""
import json
from pathlib import Path
import platform
import random
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from indel_acs import PairIndex, anchor_intervals, interval_profile


def mismatch_reaches(nx, ny, k, lce):
    extent = lce(0, 0)
    values = [extent]
    for e in range(1, k + 1):
        if extent < min(nx, ny):
            extent += 1
            extent += lce(extent, extent)
        values.append(extent)
    return values


def mismatch_intervals(pair, anchor, k):
    a, b, h = anchor.source, anchor.target, anchor.length
    n, m = len(pair.source), len(pair.target)
    left = mismatch_reaches(a, b, k, pair.bounded_lce(n-a, m-b, a, b, True))
    right = mismatch_reaches(n-a-h, m-b-h, k,
                            pair.bounded_lce(a+h, b+h, n-a-h, m-b-h))
    return [(a-left[e], a+h+right[k-e]) for e in range(k+1)]


def make_pair(n, seed):
    rng = random.Random(seed)
    x = "".join(rng.choice("ACGT") for _ in range(n))
    y = []
    counts = {"inserted": 0, "deleted": 0, "substituted": 0}
    for c in x:
        if rng.random() < 0.03:
            y.append(rng.choice("ACGT"))
            counts["inserted"] += 1
        if rng.random() < 0.03:
            counts["deleted"] += 1
        else:
            if rng.random() < 0.02:
                y.append(rng.choice([a for a in "ACGT" if a != c]))
                counts["substituted"] += 1
            else:
                y.append(c)
    return x, "".join(y), counts


def main():
    rows = []
    for n in (256, 1024, 4096):
        x, y, changes = make_pair(n, 20261130 + n)
        start = perf_counter()
        pair = PairIndex(x, y)
        anchors = pair.longest_anchors()
        indexing = perf_counter() - start
        for k in (2, 5):
            start = perf_counter()
            mismatch = interval_profile(n,
                (i for a in anchors for i in mismatch_intervals(pair, a, k)))
            mismatch_seconds = perf_counter() - start
            q0 = pair.index.queries
            start = perf_counter()
            indel = interval_profile(n,
                (i for a in anchors for i in anchor_intervals(pair, a, k)))
            indel_seconds = perf_counter() - start
            assert all(a >= b for a, b in zip(indel, mismatch))
            rows.append({"source_length": n, "target_length": len(y), "budget": k,
                         "anchors": len(anchors), "changes": changes,
                         "index_and_anchor_seconds": indexing,
                         "mismatch_extension_seconds": mismatch_seconds,
                         "indel_extension_seconds": indel_seconds,
                         "indel_lce_queries": pair.index.queries - q0,
                         "mismatch_acs": sum(mismatch) / n,
                         "indel_acs": sum(indel) / n,
                         "strictly_improved_starts": sum(a > b for a, b in zip(indel, mismatch))})
    result = {"python": platform.python_version(), "platform": platform.platform(),
              "seed_rule": "20261130 + source_length",
              "scope": "Single local run; matched anchors; source-length scores, not tree accuracy",
              "rows": rows}
    (ROOT / "checks" / "benchmark_results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
