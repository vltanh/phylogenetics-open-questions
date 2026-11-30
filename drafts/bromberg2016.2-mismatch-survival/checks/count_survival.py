#!/usr/bin/env python3
"""Exact fixed-start mismatch survival without enumerating start pairs.

Uses the established projection counts and triangular recovery of Kuksa,
Huang and Pavlovic (NIPS 2008) and GaKCo (2017). The specialization here keeps
the same maximum-window starts at every prefix length, as the calibration
theorem requires. This is not a new approximate-matching algorithm.
"""
from __future__ import annotations

import argparse
from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction
from itertools import chain, combinations, groupby
import json
from math import comb
from pathlib import Path

from mismatch_survival import read_fasta, transform


def _frequencies(entries, engine):
    if engine == "hash":
        counts = defaultdict(int)
        for key, weight in entries:
            counts[key] += weight
        return list(counts.items())
    entries = sorted(entries)
    return [(key, sum(weight for _, weight in group))
            for key, group in groupby(entries, key=lambda pair: pair[0])]


def _dot(left, right, engine):
    if engine == "hash":
        if len(left) > len(right):
            left, right = right, left
        lookup = dict(right)
        return sum(weight * lookup.get(key, 0) for key, weight in left)
    i = j = result = 0
    while i < len(left) and j < len(right):
        if left[i][0] < right[j][0]:
            i += 1
        elif left[i][0] > right[j][0]:
            j += 1
        else:
            result += left[i][1] * right[j][1]
            i += 1
            j += 1
    return result


def _windows(records, maximum, alphabet, bits):
    mask = (1 << (bits * maximum)) - 1
    for record in records:
        word = 0
        for position, symbol in enumerate(record):
            # Binary search keeps the sort engine deterministic even at encoding.
            code = bisect_left(alphabet, symbol)
            word = ((word << bits) | code) & mask
            if position + 1 >= maximum:
                yield word, 1


def count_survival(left, right, maximum, budget, *, engine="sort", diagnostics=False):
    """Return C_r(k), 0 <= k <= maximum, for one unchanged start universe.

    All words and counts are exact Python integers, not random fingerprints.
    `sort` uses comparison sorting and merging; `hash` replaces frequency
    aggregation by dictionaries, for an expected-time bound. Both are exact.
    A_j = sum_{d<=j} choose(k-d,j-d) N_d; unit-triangular subtraction recovers
    N_0,...,N_r and their sum. Runtime grows combinatorially with budget.
    """
    if maximum < 1 or budget < 0:
        raise ValueError("maximum must be positive and budget nonnegative")
    if engine not in {"sort", "hash"}:
        raise ValueError("engine must be sort or hash")
    left = [record for record in left if len(record) >= maximum]
    right = [record for record in right if len(record) >= maximum]
    m_left = sum(len(record) - maximum + 1 for record in left)
    m_right = sum(len(record) - maximum + 1 for record in right)
    total = m_left * m_right
    counts = [total] * (maximum + 1)
    stats = {"engine": engine, "fixed_start_pairs": total,
             "eligible_windows": m_left + m_right,
             "masks": 0, "projected_entries": 0,
             "candidate_pairs_enumerated": 0}
    if total == 0 or budget >= maximum:
        return (counts, stats) if diagnostics else counts
    # Sorting, instead of a set, avoids a hidden hashing assumption in sort mode.
    alphabet = [key for key, _ in groupby(sorted(chain.from_iterable(left + right)))]
    bits = max(1, (len(alphabet) - 1).bit_length())
    stats["bits_per_symbol"] = bits
    stats["maximum_word_bits"] = maximum * bits
    first = _frequencies(_windows(left, maximum, alphabet, bits), engine)
    second = _frequencies(_windows(right, maximum, alphabet, bits), engine)
    character_mask = (1 << bits) - 1
    for length in range(maximum, budget, -1):
        full_mask = (1 << (bits * length)) - 1
        exact = []
        for ignored in range(budget + 1):
            cumulative = 0
            for positions in combinations(range(length), ignored):
                erased = sum(character_mask << (bits * j) for j in positions)
                mask = full_mask ^ erased
                first_projected = _frequencies(((word & mask, count) for word, count in first), engine)
                second_projected = _frequencies(((word & mask, count) for word, count in second), engine)
                cumulative += _dot(first_projected, second_projected, engine)
                stats["masks"] += 1
                stats["projected_entries"] += len(first) + len(second)
            value = cumulative - sum(comb(length - d, ignored - d) * exact[d]
                                     for d in range(ignored))
            if value < 0:
                raise ArithmeticError("negative Hamming multiplicity: internal counting inconsistency")
            exact.append(value)
        counts[length] = sum(exact)
        # Truncating these histograms preserves the K-start universe exactly.
        # Extracting every available shorter window here would change the model.
        first = _frequencies(((word >> bits, count) for word, count in first), engine)
        second = _frequencies(((word >> bits, count) for word, count in second), engine)
    return (counts, stats) if diagnostics else counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left", type=Path)
    parser.add_argument("right", type=Path)
    parser.add_argument("--maximum", type=int, required=True)
    parser.add_argument("--budget", type=int, default=1)
    parser.add_argument("--alphabet-size", type=int, default=4)
    parser.add_argument("--engine", choices=("sort", "hash"), default="sort")
    args = parser.parse_args()
    if args.budget < 0 or args.maximum < args.budget + 2 or args.alphabet_size < 2:
        parser.error("require budget >= 0, maximum >= budget+2 and alphabet-size >= 2")
    counts, statistics = count_survival(read_fasta(args.left), read_fasta(args.right),
                                       args.maximum, args.budget, engine=args.engine, diagnostics=True)
    raw, moments = transform(counts, args.budget, Fraction(1, args.alphabet_size))
    result = {"status": "exact empirical counts; population inference requires the stated model",
              "survival_counts": counts, "normalized_exits": list(map(str, raw)),
              "moments": list(map(str, moments)), "counting": statistics,
              "algorithm_credit": "Kuksa-Huang-Pavlovic 2008; GaKCo 2017 masked-word statistics"}
    if len(moments) >= 2 and moments[0] > 0:
        result["one_component_candidate"] = str(moments[1] / moments[0])
    if len(moments) >= 3:
        result["empirical_determinant"] = str(moments[0] * moments[2] - moments[1] ** 2)
        result["determinant_note"] = "Population zero/positivity is not a finite-sample test."
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
