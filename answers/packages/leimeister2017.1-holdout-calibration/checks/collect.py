#!/usr/bin/env python3
"""Collect two reserved letter-pair observations from filtered spaced-word matches.

Pattern symbols: 1 = exact seed, 0 = scored position, ? = reserved probe.
Exactly two probes are required. Neither probe is used in candidate generation,
the score, or a greedy occurrence-assignment step (there is no assignment step).
This is a reference modified procedure, not the original FSWM implementation.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
from calibrate import DNA_PAIRS

BASES = "ACGT"
HOXD70 = ((91, -114, -31, -123), (-114, 100, -125, -31),
          (-31, -125, 100, -114), (-123, -31, -114, 91))
SCORE = {a+b: HOXD70[i][j] for i, a in enumerate(BASES) for j, b in enumerate(BASES)}


def read_fasta(path):
    records, parts = [], []
    for line in Path(path).read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        if line.startswith(">"):
            if parts:
                records.append("".join(parts).upper())
                parts = []
        else:
            parts.append(line)
    if parts:
        records.append("".join(parts).upper())
    if not records:
        raise ValueError("empty FASTA input")
    return records


def offsets(pattern):
    if not pattern or set(pattern) - {"0", "1", "?"} or pattern.count("?") != 2:
        raise ValueError("pattern must contain exactly two ? probes and otherwise only 0 or 1")
    return ([i for i,c in enumerate(pattern) if c == "1"],
            [i for i,c in enumerate(pattern) if c == "0"],
            [i for i,c in enumerate(pattern) if c == "?"])


def collect(left, right, pattern, threshold=0, stride=1):
    seed, scored, probes = offsets(pattern)
    if stride <= 0:
        raise ValueError("stride must be positive")
    size = len(pattern)
    table = defaultdict(list)
    # Ambiguous-letter windows are removed by the input alphabet requirement.
    # Users should supply A/C/G/T blocks; filtering ambiguous probe values in a
    # probabilistic model would itself require an additional missingness model.
    if any(set(s)-set(BASES) for s in left+right):
        raise ValueError("only A/C/G/T records accepted; resolve or split ambiguous regions first")
    for r, seq in enumerate(right):
        for j in range(0, len(seq)-size+1, stride):
            table[tuple(seq[j+k] for k in seed)].append((r,j))
    counts, considered = Counter(), 0
    for seq in left:
        for i in range(0, len(seq)-size+1, stride):
            for r,j in table.get(tuple(seq[i+k] for k in seed), ()):
                target = right[r]
                considered += 1
                if sum(SCORE[seq[i+k]+target[j+k]] for k in scored) <= threshold:
                    continue
                x, y = (seq[i+k]+target[j+k] for k in probes)
                counts[x,y] += 1
    return counts, considered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left", type=Path)
    parser.add_argument("right", type=Path)
    parser.add_argument("--pattern", default="110000??")
    parser.add_argument("--threshold", type=int, default=0, help="retain iff score is strictly greater than this number")
    parser.add_argument("--stride", type=int, default=1)
    args = parser.parse_args()
    counts, considered = collect(read_fasta(args.left), read_fasta(args.right), args.pattern, args.threshold, args.stride)
    print(json.dumps({"alphabet": DNA_PAIRS,
          "background": {x:"1/16" for x in DNA_PAIRS},
          "counts": [[a,b,n] for (a,b),n in sorted(counts.items())],
          "collection": {"pattern": args.pattern, "strict_score_threshold": args.threshold,
                         "stride": args.stride, "seed_candidates": considered,
                         "retained": sum(counts.values()), "greedy_assignment": False},
          "model_notice": "The uniform background is an explicit assumption; all-window records need not be independent. Reserved sites are excluded from this collector's seed and score."},
          indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
