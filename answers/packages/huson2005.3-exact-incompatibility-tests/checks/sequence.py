#!/usr/bin/env python3
"""Test tree compatibility in a complete DNA or binary FASTA alignment."""

import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


def fasta(path):
    records = {}
    name = None
    for raw in Path(path).read_text().splitlines():
        line = raw.strip()
        if not line:
            continue
        if line.startswith(">"):
            name = line[1:].strip()
            if not name or name in records:
                raise ValueError("Each record needs a distinct, nonempty name")
            records[name] = []
        elif name is None:
            raise ValueError("Missing FASTA header")
        else:
            records[name].append(line.upper())
    return {name: "".join(lines) for name, lines in records.items()}


def radius_ok(z, sites, multiplier, error):
    """Check multiplier * exp(-sites * z² / 2) <= error by a rational upper bound."""
    target = F(multiplier) / error
    degree = max(1024, target.numerator.bit_length())
    base = 1 + sites * z**2 / (2 * degree)
    return base.numerator**degree * target.denominator >= base.denominator**degree * target.numerator


def safe_radius(sites, taxa, alpha, scale):
    if not 0 < alpha < 1 or sites <= 0 or taxa <= 0:
        raise ValueError("Positive dimensions and a level strictly between zero and one required")
    denom = 1000 * sites
    lo, hi = 0, denom
    multiplier = 2 * taxa**2
    while not radius_ok(F(hi, denom), sites, multiplier, alpha):
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if radius_ok(F(mid, denom), sites, multiplier, alpha):
            hi = mid
        else:
            lo = mid
    return scale * F(hi, denom)


def clip(x):
    return max(F(0), min(F(1), x))


def witness(scores, names, width):
    """Return the first certified low pairing of a quartet in the symmetric table."""
    low, high = {}, {}
    for (a, b), score in scores.items():
        low[a, b] = low[b, a] = clip(score - width)
        high[a, b] = high[b, a] = clip(score + width)
    for a, b, c, d in combinations(names, 4):
        for j, k, l in ((b, c, d), (c, b, d), (d, b, c)):
            upper = high[a, j] * high[k, l]
            lower = min(low[a, k] * low[j, l], low[a, l] * low[j, k])
            if upper < lower:
                return {"low_pairing": [[a, j], [k, l]], "upper": str(upper),
                        "lower_for_both_others": str(lower)}
    return None


def test(records, alphabet="ACGT", alpha=F(1, 20), width=None):
    """The alphabet is fixed before sampling. Indels and missing data require another model."""
    if alphabet not in ("ACGT", "01"):
        raise ValueError("Use ACGT or 01")
    taxa = len(records)
    lengths = {len(s) for s in records.values()}
    if taxa < 4 or len(lengths) != 1 or 0 in lengths:
        raise ValueError("Provide at least four aligned, nonempty sequences")
    if any(set(row) - set(alphabet) for row in records.values()):
        raise ValueError("Nonalphabet state in a sequence")
    alpha = F(alpha)
    if not 0 < alpha < 1:
        raise ValueError("Use a significance level in (0,1)")
    sites = lengths.pop()
    size = len(alphabet)
    scale = F(size, 2 * (size - 1))
    if width is None:
        width = safe_radius(sites, taxa, alpha, scale)
    else:
        width = F(width)
        if width < 0 or not radius_ok(width / scale, sites, 2 * taxa**2, alpha):
            raise ValueError("The specified interval width has no level certificate")
    scores = {}
    for a, b in combinations(records, 2):
        same = sum(x == y for x, y in zip(records[a], records[b]))
        scores[a, b] = F(size * same - sites, (size - 1) * sites)
    proof = witness(scores, records, width)
    return {"reject": proof is not None, "witness": proof, "pair_radius": str(width),
            "sites": sites, "taxa": taxa, "level": str(alpha), "alphabet": alphabet}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("alignment", type=Path)
    parser.add_argument("--alphabet", choices=["ACGT", "01"], default="ACGT")
    parser.add_argument("--alpha", type=F, default=F(1, 20))
    parser.add_argument("--width", type=F, help="preassigned half-width subject to level certification")
    args = parser.parse_args()
    print(json.dumps(test(fasta(args.alignment), args.alphabet, args.alpha, args.width), indent=2))
