"""Infer a serial clock HGT network from independent aligned JC69 loci."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import log, log1p, sqrt
from pathlib import Path

from histograms import decode


def jc_distance(p):
    return -0.75 * log1p(-4 * p / 3)


def from_alignments(data):
    """Choose a common depth tolerance from simultaneous mismatch intervals."""
    loci = data["loci"]
    delta = float(data.get("delta", 0.05))
    if not loci or len(loci[0]) < 2 or not 0 < delta < 1:
        raise ValueError("Expected aligned loci on at least two taxa and 0 < delta < 1")
    n = len(loci[0])
    pairs = list(combinations(range(n), 2))
    counts = {ij: Counter() for ij in pairs}
    depth_error = Fraction(0)
    for locus in loci:
        if len(locus) != n or not locus[0] or any(
                len(seq) != len(locus[0]) or set(seq) - set("ACGT") for seq in locus):
            raise ValueError("Each locus needs one equal-length ACGT sequence per taxon")
        length = len(locus[0])
        radius = sqrt(log(2 * len(pairs) * len(loci) / delta) / (2 * length))
        for i, j in pairs:
            q = sum(a != b for a, b in zip(locus[i], locus[j])) / length
            if q + radius >= 0.75:
                raise ValueError("JC69 interval reaches saturation at this confidence level")
            low = Fraction.from_float(jc_distance(max(0, q - radius)))
            high = Fraction.from_float(jc_distance(q + radius))
            counts[i, j][(low + high) / 2] += 1
            depth_error = max(depth_error, (high - low) / 4)
    observed = {"n": n, "empirical": True, "depth_error": depth_error, "pairs": [
        {"i": i, "j": j, "atoms": [(d, Fraction(count, len(loci)))
                                  for d, count in counts[i, j].items()]}
        for i, j in pairs]}
    return {"network": decode(observed), "simultaneous_depth_error": depth_error}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    result = from_alignments(json.loads(args.input.read_text()))
    print(json.dumps(result, default=lambda v: float(v), indent=2))
