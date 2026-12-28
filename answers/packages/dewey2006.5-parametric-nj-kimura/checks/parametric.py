"""Exact corrected-distance neighbor joining along a rational score line."""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, pairwise
import json
from math import gcd, lcm
from pathlib import Path


def summary_set(left, right):
    """Global alignments, counting four XOR differences, gap letters and runs."""
    symbols = {c: i for i, c in enumerate("ACGT")}
    try:
        left, right = tuple(map(symbols.__getitem__, left)), tuple(map(symbols.__getitem__, right))
    except KeyError as error:
        raise ValueError("expected sequences over the uppercase ACGT alphabet") from error

    @lru_cache(maxsize=None)
    def visit(i, j, last):
        if i == len(left) and j == len(right):
            return frozenset({(0,) * 6})
        values = set()
        starts = []
        if i < len(left) and j < len(right):
            starts.append((i + 1, j + 1, 0, left[i] ^ right[j]))
        if i < len(left):
            starts.append((i + 1, j, 1, 4))
        if j < len(right):
            starts.append((i, j + 1, 2, 4))
        for a, b, state, count in starts:
            for remainder in visit(a, b, state):
                summary = list(remainder)
                summary[count] += 1
                if state and state != last:
                    summary[5] += 1
                values.add(tuple(summary))
        return frozenset(values)
    return visit(0, 0, 0)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def score_line_supports(summaries, offset, direction):
    best_intercept = {}
    for summary in summaries:
        key, value = dot(direction, summary), dot(offset, summary)
        best_intercept[key] = max(value, best_intercept.get(key, value))
    stack = []
    for slope, intercept in sorted(best_intercept.items()):
        start = None
        while stack:
            s, v, left = stack[-1]
            start = F(v - intercept, slope - s)
            if left is None or start > left:
                break
            stack.pop()
        stack.append((slope, intercept, start if stack else None))
    return [left for _, _, left in stack if left is not None]


def best_at(summaries, offset, direction, t):
    weights = tuple(a + t * b for a, b in zip(offset, direction))
    return min(summaries, key=lambda summary: (-dot(weights, summary), summary))


def aligned_factors(summary, model):
    total = sum(summary[:4])
    if total <= 0:
        raise ValueError("no aligned residue pairs")
    p, q, r = (F(x, total) for x in summary[1:4])
    if model == "JC":
        factors = (1 - F(4, 3) * (p + q + r),)
    elif model == "K80":
        factors = (1 - 2 * q - p - r, 1 - 2 * q - p - r, 1 - 2 * (p + r))
    elif model == "K81":
        factors = (1 - 2 * (p + q), 1 - 2 * (p + r), 1 - 2 * (q + r))
    else:
        raise ValueError("unknown distance model")
    if any(x <= 0 for x in factors):
        raise ValueError(f"{model} correction has a nonpositive logarithm argument")
    weight = F(1)
    for x in factors:
        weight *= x
    return 1 / weight


def coprime_powers(bases, coefficients):
    """Compress an integer-powered product without factoring large integers."""
    common = lcm(*(c.denominator for c in coefficients.values()))
    terms = {}

    def add(base, exponent):
        if base != 1 and exponent:
            total = terms.get(base, 0) + exponent
            if total:
                terms[base] = total
            else:
                terms.pop(base, None)

    for index, coefficient in coefficients.items():
        power = int(coefficient * common)
        base = bases[index]
        add(base.numerator, power)
        add(base.denominator, -power)
    while True:
        for a, b in combinations(terms, 2):
            factor = gcd(a, b)
            if factor == 1:
                continue
            pa, pb = terms.pop(a), terms.pop(b)
            add(factor, pa + pb)
            add(a // factor, pa)
            add(b // factor, pb)
            break
        else:
            return terms


def series_log(value, steps):
    if value < 1:
        lo, hi = series_log(1 / value, steps)
        return -hi, -lo
    z = (value - 1) / (value + 1)
    total = F(0)
    term = z
    for j in range(steps):
        total += 2 * term / (2 * j + 1)
        term *= z * z
    remainder = 2 * term / ((2 * steps + 1) * (1 - z * z))
    return total, total + remainder


@lru_cache(maxsize=16384)
def normalized_log_bounds(integer, steps):
    exponent = integer.bit_length() - 1
    if 2 * integer >= 3 * (1 << exponent):
        exponent += 1
    lo, hi = series_log(F(integer, 1 << exponent), steps)
    return exponent, lo, hi


def compare_form(bases, coefficients):
    powers = coprime_powers(bases, coefficients)
    if not powers:
        return 0
    if all(c > 0 for c in powers.values()):
        return 1
    if all(c < 0 for c in powers.values()):
        return -1
    steps = 4
    while True:
        lo, hi = F(0), F(0)
        twos = 0
        for base, coefficient in powers.items():
            exponent, a, b = normalized_log_bounds(base, steps)
            twos += coefficient * exponent
            if coefficient < 0:
                a, b = b, a
            lo += coefficient * a
            hi += coefficient * b
        if twos:
            a, b = series_log(F(2), steps)
            if twos < 0:
                a, b = b, a
            lo += twos * a
            hi += twos * b
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        steps *= 2


def linear(*pairs):
    sums = defaultdict(F)
    for scalar, form in pairs:
        for i, coefficient in form.items():
            sums[i] += scalar * coefficient
    return {i: c for i, c in sums.items() if c}


def exact_nj(n, bases):
    """Return the split signatures and lexicographic join history."""
    active = list(range(n))
    masks = {i: 1 << i for i in active}
    full = (1 << n) - 1
    d = {}
    splits, history = set(), []
    indices = list(combinations(active, 2))
    bases = tuple(map(F, bases))
    if n < 3 or len(bases) != len(indices) or any(base <= 0 for base in bases):
        raise ValueError("expected one positive log base per unordered pair")
    for index, (i, j) in enumerate(indices):
        d[i, j] = d[j, i] = {index: F(1)}
    for new in range(n, 2 * n - 3):
        m = len(active)
        rows = {i: linear(*[(1, d[i, j]) for j in active if j != i]) for i in active}
        winner, best = None, None
        for i, j in combinations(active, 2):
            score = linear((m - 2, d[i, j]), (-1, rows[i]), (-1, rows[j]))
            if best is None or compare_form(bases, linear((1, score), (-1, best))) < 0:
                winner, best = (i, j), score
        i, j = winner
        history.append(winner)
        active.remove(i)
        active.remove(j)
        for k in active:
            d[new, k] = d[k, new] = linear(
                (F(1, 2), d[i, k]), (F(1, 2), d[j, k]), (F(-1, 2), d[i, j])
            )
        active.append(new)
        masks[new] = masks[i] | masks[j]
        splits.add(min(masks[new], full ^ masks[new]))
    return tuple(sorted(splits)), tuple(history)


def cells(n, pair_summaries, offset, direction, start, end, model):
    offset, direction = tuple(map(F, offset)), tuple(map(F, direction))
    start, end = F(start), F(end)
    pair_summaries = tuple(tuple(map(tuple, support)) for support in pair_summaries)
    if n < 3 or len(pair_summaries) != n * (n - 1) // 2 or any(
        not support or any(len(v) != 6 or any(type(x) is not int or x < 0 for x in v)
                           for v in support)
        for support in pair_summaries
    ):
        raise ValueError("one nonempty six-count summary set per unordered taxon pair is required")
    if len(offset) != 6 or len(direction) != 6 or start > end:
        raise ValueError("expected two score vectors and an ordered closed interval")
    cutpoints = {start, end}
    for support in pair_summaries:
        cutpoints.update(x for x in score_line_supports(support, offset, direction)
                         if start < x < end)
    boundaries = sorted(cutpoints)
    locations = [(x, x, x) for x in boundaries]
    locations.extend((a, b, (a + b) / 2) for a, b in pairwise(boundaries))
    memo = {}
    for a, b, witness in sorted(locations):
        summaries = tuple(best_at(s, offset, direction, witness) for s in pair_summaries)
        if summaries not in memo:
            bases = []
            reasons = []
            for index, summary in enumerate(summaries):
                try:
                    bases.append(aligned_factors(summary, model))
                except ValueError as error:
                    reasons.append({"pair_index": index, "reason": str(error)})
            memo[summaries] = ({"undefined": reasons} if reasons
                               else dict(zip(("splits", "history"), exact_nj(n, bases))))
        yield {"start": str(a), "end": str(b), "kind": "point" if a == b else "open",
               **memo[summaries]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON input with raw sequences or summary sets")
    parser.add_argument("--model", choices=("JC", "K80", "K81"), default="K80")
    args = parser.parse_args()
    data = json.loads(args.input.read_text(), parse_float=F)
    if "sequences" in data:
        n = len(data["sequences"])
        supports = [summary_set(a, b) for a, b in combinations(data["sequences"], 2)]
    else:
        n = data["taxa"]
        supports = [tuple(map(tuple, support)) for support in data["pair_summaries"]]
    result = list(cells(n, supports, data["offset"], data["direction"],
                        data["start"], data["end"], args.model))
    print(json.dumps({"model": args.model, "cells": result}, indent=2))


if __name__ == "__main__":
    main()
