"""Estimate unrooted quartet weights from independent aligned DNA loci."""
from fractions import Fraction
from itertools import combinations
import json
import math
import statistics
import sys


def pair_score(left, right, block, terms):
    value, prefix = Fraction(0), Fraction(1)
    for j in range(terms):
        offset = j * block
        changes = sum(left[i] != right[i] for i in range(offset, offset + block))
        prefix *= Fraction(4 * changes, 3 * block)
        value += prefix / (j + 1)
    return value


def weight(distances, a, b, c, d):
    def pair(i, j):
        return distances[min(i, j), max(i, j)]
    x = pair(a, b) + pair(c, d)
    y = pair(a, c) + pair(b, d)
    z = pair(a, d) + pair(b, c)
    return max(0, max(y, z) - x) * Fraction(1, 2)


def split_weight(distances, left, right):
    return min(weight(distances, a, b, c, d)
               for a, b in combinations(left, 2)
               for c, d in combinations(right, 2))


def estimate(data):
    taxa, loci, groups = data["taxa"], data["loci"], data["groups"]
    n = len(taxa)
    if not (n >= 4 and all(isinstance(x, str) and x for x in taxa) and len(set(taxa)) == n):
        raise ValueError("Supply distinct nonempty taxon names.")
    if not (type(groups) is int and 0 < groups <= len(loci) and groups % 2):
        raise ValueError("Supply an odd positive group count at most the locus count.")
    q = Fraction(str(data["cap"]))
    if not 0 < q < 1:
        raise ValueError("The cap on expected scaled mismatch must lie in (0,1).")
    block = math.ceil(Fraction(4, 3) / (1 - q))
    for rows in loci:
        if (not isinstance(rows, list) or len(rows) != n or
                any(not isinstance(s, str) or len(s) != len(rows[0])
                    or set(s) - set("ACGT") for s in rows)):
            raise ValueError("Each locus needs aligned ACGT rows in taxon order.")
    terms = min(len(rows[0]) for rows in loci) // block
    if terms == 0:
        raise ValueError(f"Each locus needs at least {block} sites at this cap.")
    size = len(loci) // groups
    distances = {}
    for a, b in combinations(range(n), 2):
        means = []
        for g in range(groups):
            total = sum(pair_score(rows[a], rows[b], block, terms)
                        for rows in loci[g*size:(g+1)*size])
            means.append(total / size)
        distances[a, b] = statistics.median(means)
    quartets = []
    for a, b, c, d in combinations(range(n), 4):
        for i, j, k, l in [(a, b, c, d), (a, c, b, d), (a, d, b, c)]:
            quartets.append(dict(left=[taxa[i], taxa[j]], right=[taxa[k], taxa[l]],
                                 weight=str(weight(distances, i, j, k, l))))
    candidates = []
    for subset in data.get("splits", []):
        if (not isinstance(subset, list) or not set(subset) <= set(taxa) or
                len(subset) != len(set(subset)) or not 2 <= len(subset) <= n-2):
            raise ValueError("Give one nontrivial side of each candidate split.")
        left = [taxa.index(t) for t in subset]
        right = sorted(set(range(n)) - set(left))
        candidates.append(dict(left=subset, right=[taxa[i] for i in right],
                               weight=str(split_weight(distances, left, right))))
    return dict(units="JC decay", sites_used=terms*block, loci_used=groups*size,
                block=block, terms=terms, groups=groups, group_size=size,
                quartets=quartets, splits=candidates)


if __name__ == "__main__":
    json.dump(estimate(json.load(sys.stdin)), sys.stdout, indent=2)
    print()
