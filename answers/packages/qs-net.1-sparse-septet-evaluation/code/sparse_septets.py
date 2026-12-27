#!/usr/bin/env python3
"""Exact, streaming QS-Net 3|4 weights from a sparse sextet dictionary.

Taxa are distinct integers. Weights may be int or fractions.Fraction.
The yielded weights are *twice* the published QS-Net weights, retaining
integer arithmetic for integer site counts. Divide by 2L for an L-site MSA.
This does not implement QS-Net's later 3|n or m|n expansion stages.
"""
from __future__ import annotations

from collections import Counter
from itertools import combinations, permutations
from fractions import Fraction
import argparse
import json
import sys


def key(left, right):
    """Unordered split with increasing sides; each side has three taxa."""
    a, b = tuple(sorted(left)), tuple(sorted(right))
    if len(a) != 3 or len(b) != 3 or len(set(a + b)) != 6:
        raise ValueError("a sextet needs six distinct taxa in two triples")
    return tuple(sorted((a, b)))


def support(k):
    return tuple(sorted(k[0] + k[1]))


def cycle_terms(a, b, c, d, e, f, g):
    return ((key((a,b,c),(d,e,f)), 1),
            (key((a,b,g),(d,e,f)), -1),
            (key((a,b,g),(c,d,e)), 1),
            (key((a,f,g),(c,d,e)), -1),
            (key((a,f,g),(b,c,d)), 1),
            (key((e,f,g),(b,c,d)), -1),
            (key((e,f,g),(a,b,c)), 1))


def coefficient_rows():
    """The 72 distinct coefficient rows in the released MinSeptet.cpp."""
    rows = set()
    for a,b,c in permutations(range(3)):
        for d,e,f,g in permutations(range(3,7)):
            row = Counter()
            for k, sign in cycle_terms(a,b,c,d,e,f,g):
                row[k] += sign
            rows.add(tuple(sorted((k,v) for k,v in row.items() if v)))
    assert len(rows) == 72
    return tuple(sorted(rows))


ROWS = coefficient_rows()


def local_twice(left, right, weights):
    """Exact max(0,min of the 72 seven-term sums)."""
    labels = tuple(sorted(left)) + tuple(sorted(right))
    if len(left) != 3 or len(right) != 4 or len(set(labels)) != 7:
        raise ValueError("a septet needs a triple and a disjoint quadruple")
    value = None
    for row in ROWS:
        z = sum(sign * weights.get(key((labels[i] for i in l),
                                      (labels[i] for i in r)), 0)
                for (l,r),sign in row)
        if z <= 0:
            return 0
        if value is None or z < value:
            value = z
    return value


def sparse_septets(taxa, weights):
    """Yield ((triple, quadruple), twice_weight) for every positive septet.

    Each active seven-set is processed exactly once, owned by its
    lexicographically least nonzero six-taxon support. No seven-set table
    or global candidate set is stored. Dictionary operations are expected
    O(1); each sextet/septet key has bounded length.
    """
    taxa = tuple(taxa)
    if len(set(taxa)) != len(taxa):
        raise ValueError("duplicate taxa")
    universe = set(taxa)
    w = {}
    for k, value in weights.items():
        k = key(*k)
        if not set(support(k)) <= universe or value < 0:
            raise ValueError("nonnegative weights on the supplied taxa required")
        if value:
            w[k] = w.get(k, 0) + value
    active = {support(k) for k in w}
    for six in active:
        inside = set(six)
        for x in taxa:
            if x in inside:
                continue
            seven = tuple(sorted(six + (x,)))
            owner = min(t for t in combinations(seven, 6) if t in active)
            if owner != six:
                continue
            for left in combinations(seven, 3):
                left_set = set(left)
                right = tuple(x for x in seven if x not in left_set)
                z = local_twice(left, right, w)
                if z > 0:
                    yield ((left, right), z)


def alignment_sextets(sequences):
    """Literal integer 3|3 site counts; small-input reference initializer."""
    taxa = tuple(sorted(sequences))
    lengths = {len(sequences[t]) for t in taxa}
    if len(lengths) != 1 or not lengths or next(iter(lengths)) == 0:
        raise ValueError("nonempty equal-length sequences required")
    result = {}
    for six in combinations(taxa, 6):
        for left in combinations(six, 3):
            if six[0] not in left:
                continue
            right = tuple(t for t in six if t not in left)
            count = sum(len({sequences[t][j] for t in left}) == 1
                        and len({sequences[t][j] for t in right}) == 1
                        and sequences[left[0]][j] != sequences[right[0]][j]
                        for j in range(next(iter(lengths))))
            if count:
                result[key(left, right)] = count
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON with taxa and sextets, or sequences")
    args = parser.parse_args()
    with open(args.input) as f:
        data = json.load(f)
    if "sequences" in data:
        seqs = {int(k): v for k,v in data["sequences"].items()}
        taxa, weights = sorted(seqs), alignment_sextets(seqs)
        normalization = 2 * len(next(iter(seqs.values())))
    else:
        taxa = data["taxa"]
        weights = {}
        for record in data["sextets"]:
            k = key(record["left"], record["right"])
            weights[k] = weights.get(k, 0) + Fraction(str(record["weight"]))
        normalization = 2
    for (a,b), z in sparse_septets(taxa, weights):
        print(json.dumps({"left": a, "right": b,
                          "weight": str(Fraction(z) / normalization)}))


if __name__ == "__main__":
    main()
