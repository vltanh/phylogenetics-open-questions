#!/usr/bin/env python3
"""Exact QS-Net full splits with at least three taxa on each side.

This uses a positive 3|4 table (missing keys mean zero), the source's
3|m and 4|4 formulas, and a complete anchored-certificate decoder.
It does not compute the separate 1|m and 2|m quartet-based outputs.
All routines preserve the units of the input septet table. The CLI feeds
twice the site-count weights from sparse_septets.py and normalizes last.
The dense candidate-verification bound is O(n^14), not a claimed speedup
over the article's full reconstruction bound.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import combinations
import json

from sparse_septets import alignment_sextets, key, sparse_septets


def septet_key(triple, quadruple):
    t, d = tuple(sorted(triple)), tuple(sorted(quadruple))
    if len(t) != 3 or len(d) != 4 or len(set(t + d)) != 7:
        raise ValueError("a septet needs a triple and a disjoint quadruple")
    return t, d


def right_minimum(triple, other, table):
    """H(T,E) = min_{D subset E, |D|=4} F(T,D)."""
    if len(other) < 4:
        raise ValueError("the larger side must contain at least four taxa")
    best = None
    t = tuple(sorted(triple))
    for d in combinations(sorted(other), 4):
        value = table.get((t, d), 0)
        if value == 0:
            return 0
        if best is None or value < best:
            best = value
    return best


def four_by_four(left, right, table):
    """The eight differences of QS-Net equation (3), exactly."""
    if len(left) != 4 or len(right) != 4 or set(left) & set(right):
        raise ValueError("two disjoint quadruples required")
    best = None
    for a, b in ((tuple(left), tuple(right)), (tuple(right), tuple(left))):
        for x in a:
            t = tuple(sorted(y for y in a if y != x))
            value = table.get((t, tuple(sorted(b))), 0)
            value -= right_minimum(t, b + (x,), table)
            if value <= 0:
                return 0
            if best is None or value < best:
                best = value
    return best


def balanced_weight(left, right, table):
    """Minimum over all 4|4 restrictions, as in source equation (4)."""
    if min(len(left), len(right)) < 4 or set(left) & set(right):
        raise ValueError("disjoint sides of size at least four required")
    best = None
    for a in combinations(sorted(left), 4):
        for b in combinations(sorted(right), 4):
            value = four_by_four(a, b, table)
            if value == 0:
                return 0
            if best is None or value < best:
                best = value
    return best


def decode_side(taxa, triple, quadruple, table):
    """Recover the triple's full side from one candidate certificate.

    Exactness is guaranteed when the quadruple minimizes F(triple,D)
    within the opposite side of a positive balanced full split.
    Arbitrary certificates can produce false candidates; verify them.
    """
    t, d = septet_key(triple, quadruple)
    threshold = table.get((t, d), 0)
    left = set(t)
    for x in taxa:
        if x not in left and x not in d:
            if right_minimum(t, d + (x,), table) < threshold:
                left.add(x)
    return tuple(sorted(left))


def positive_full_splits(taxa, septets):
    """Yield every positive full QS-Net split with minimum side >=3 once.

    n>=7. Taxa are distinct integers, input septets are nonnegative, and
    missing entries are zero. Each balanced split is oriented to contain
    a fixed anchor on its first side. Deduplication stores decoded sides,
    including rejected candidates; memory is O(n+table_size+n*C), where C
    is their number. Verification never treats a decoded side as positive
    without evaluating the actual full weight.
    """
    taxa = tuple(taxa)
    if len(taxa) < 7 or len(set(taxa)) != len(taxa):
        raise ValueError("at least seven distinct integer taxa required")
    universe = set(taxa)
    table = {}
    for (t, d), value in septets.items():
        k = septet_key(t, d)
        if not set(k[0] + k[1]) <= universe or value < 0:
            raise ValueError("nonnegative septet weights on supplied taxa required")
        if value:
            table[k] = table.get(k, 0) + value

    # For n>=7 the smaller three-taxon side specifies a unique full split.
    for t in combinations(sorted(taxa), 3):
        b = tuple(x for x in taxa if x not in t)
        value = right_minimum(t, b, table)
        if value > 0:
            yield (t, tuple(sorted(b))), value

    # Only positive anchored septets can certify a positive balanced split.
    anchor = taxa[0]
    seen = set()
    for t, d in table:
        if anchor not in t:
            continue
        a = decode_side(taxa, t, d, table)
        if len(a) < 4 or len(taxa) - len(a) < 4 or a in seen:
            continue
        seen.add(a)
        b = tuple(x for x in taxa if x not in a)
        value = balanced_weight(a, b, table)
        if value > 0:
            yield (a, tuple(sorted(b))), value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON: sequences, sextets, or septets")
    args = parser.parse_args()
    with open(args.input) as handle:
        data = json.load(handle)
    if "septets" in data:
        taxa = data["taxa"]
        table = {}
        for row in data["septets"]:
            k = septet_key(row["left"], row["right"])
            table[k] = table.get(k, 0) + Fraction(str(row["weight"]))
        normalization = 1
    else:
        if "sequences" in data:
            seqs = {int(k): v for k, v in data["sequences"].items()}
            taxa, weights = tuple(seqs), alignment_sextets(seqs)
            normalization = 2 * len(next(iter(seqs.values())))
        else:
            taxa, weights = data["taxa"], {}
            for row in data["sextets"]:
                k = key(row["left"], row["right"])
                weights[k] = weights.get(k, 0) + Fraction(str(row["weight"]))
            normalization = 2
        table = dict(sparse_septets(taxa, weights))
    for (a, b), value in positive_full_splits(taxa, table):
        print(json.dumps({"left": a, "right": b,
                          "weight": str(Fraction(value) / normalization)}))


if __name__ == "__main__":
    main()
