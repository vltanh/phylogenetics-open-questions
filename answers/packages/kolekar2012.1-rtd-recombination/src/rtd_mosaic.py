#!/usr/bin/env python3
"""Exact RTD sufficient statistics and a boundary-correct breakpoint scan.

Kolekar's convention selects greedy, non-overlapping literal matches.
The return is the number of intervening letters.
No evolutionary model or statistical significance is asserted.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
import json
from math import sqrt
from pathlib import Path


@dataclass(frozen=True)
class Moments:
    count: int = 0
    total: int = 0
    squares: int = 0

    def add(self, gap: int) -> "Moments":
        assert gap >= 0
        return Moments(self.count + 1, self.total + gap, self.squares + gap * gap)

    def mean_variance(self) -> tuple[Fraction, Fraction]:
        if not self.count:
            return Fraction(0), Fraction(0)
        mean = Fraction(self.total, self.count)
        return mean, Fraction(self.squares, self.count) - mean * mean


ZERO = Moments()


def raw_returns(sequence: str, word: str) -> list[int]:
    """Literal implementation, independent of the scan preprocessing."""
    if not word:
        raise ValueError("empty words are not defined")
    start, previous_end, gaps = 0, None, []
    while True:
        p = sequence.find(word, start)
        if p < 0:
            return gaps
        if previous_end is not None:
            gaps.append(p - previous_end)
        previous_end = p + len(word)
        start = previous_end


def profile(sequence: str, k: int) -> dict[str, tuple[int, ...]]:
    if k < 1:
        raise ValueError("k must be positive")
    words = {sequence[i:i+k] for i in range(len(sequence)-k+1)}
    # Missing words and single matches both represent the empty multiset.
    return {word: tuple(sorted(gaps)) for word in words
            if (gaps := raw_returns(sequence, word))}


def long_run_sequence(separator: int, runs: list[int]) -> str:
    return "C" * separator + "".join("A" * a + "C" * separator for a in runs)


def run_formula(separator: int, runs: list[int], word: str) -> Counter[int]:
    """Closed formula from Proposition 2.2."""
    k, r = len(word), len(runs)
    if not k or min([separator] + runs) < k:
        raise ValueError("require 1 <= k <= each run length including the separator")
    if set(word) == {"A"}:
        return Counter({0: sum(a // k - 1 for a in runs)}) + Counter(
            separator + a % k for a in runs[:-1])
    if set(word) == {"C"}:
        return Counter({0: (r + 1) * (separator // k - 1)}) + Counter(
            a + separator % k for a in runs)
    transitions = sum(a != b for a, b in zip(word, word[1:]))
    if set(word) == {"A", "C"} and transitions == 1:
        use = runs[:-1] if word[0] == "C" else runs[1:]
        return Counter(a + separator - k for a in use)
    return Counter()


def _word_occurrences(sequence: str, k: int) -> dict[str, list[int]]:
    occurrences: dict[str, list[int]] = defaultdict(list)
    for p in range(len(sequence) - k + 1):
        occurrences[sequence[p:p+k]].append(p)
    return dict(occurrences)


def _suffix_table(positions: list[int], k: int) -> list[Moments]:
    """H_i is the greedy return summary starting at occurrence i.

    The next index is found by two pointers, then the recurrence is evaluated
    backwards. This is what handles a suffix's changing greedy phase.
    """
    n, next_index = len(positions), []
    j = 0
    for i, p in enumerate(positions):
        j = max(j, i + 1)
        while j < n and positions[j] < p + k:
            j += 1
        next_index.append(j)
    table = [ZERO] * (n + 1)
    for i in range(n - 1, -1, -1):
        j = next_index[i]
        if j < n:
            table[i] = table[j].add(positions[j] - positions[i] - k)
    return table


def _component(left: Moments, right: Moments, metric: str):
    ml, vl = left.mean_variance()
    mr, vr = right.mean_variance()
    if metric == "mean-variance":
        return (ml - mr) ** 2 + (vl - vr) ** 2
    if metric == "mean-sd":
        # Squared published mean/SD Euclidean distance; floating arithmetic.
        return float((ml - mr) ** 2) + (sqrt(float(vl)) - sqrt(float(vr))) ** 2
    raise ValueError(metric)


def scan(sequence: str, k: int, metric: str = "mean-variance", snapshots=False):
    """Scan b=0,...,n for sequence[:b] versus sequence[b:].

    At most two word components change per step. Returns exact rational scores
    for mean-variance or floating scores for the original mean-SD statistic.
    Complexity is O(n) arithmetic operations and O(n) stored words/positions for
    fixed k; slicing word labels costs O(k) in this portable implementation.
    Optional snapshots deliberately cost O(n*d), for validation only.
    """
    if k < 1:
        raise ValueError("k must be positive")
    occurrences = _word_occurrences(sequence, k)
    tables = {w: _suffix_table(ps, k) for w, ps in occurrences.items()}
    right_index = dict.fromkeys(occurrences, 0)
    left = dict.fromkeys(occurrences, ZERO)
    right = {w: t[0] for w, t in tables.items()}
    last_left: dict[str, int] = {}
    components = {w: _component(left[w], right[w], metric) for w in occurrences}
    score = sum(components.values(), Fraction(0) if metric == "mean-variance" else 0.0)
    updates = 0
    rows = []
    for b in range(len(sequence) + 1):
        row = {"breakpoint": b, "score": score}
        if snapshots:
            row.update(left=dict(left), right=dict(right))
        rows.append(row)
        if b == len(sequence):
            break
        changed = set()
        # Shift suffix start b -> b+1: remove exactly the occurrence at b.
        if b + k <= len(sequence):
            word = sequence[b:b+k]
            right_index[word] += 1
            right[word] = tables[word][right_index[word]]
            changed.add(word)
        # Shift prefix end b -> b+1: a match at b+1-k has just become complete.
        p = b + 1 - k
        if p >= 0:
            word = sequence[p:p+k]
            old = last_left.get(word)
            if old is None or p >= old + k:
                if old is not None:
                    left[word] = left[word].add(p - old - k)
                last_left[word] = p
                changed.add(word)
        for word in changed:
            score -= components[word]
            components[word] = _component(left[word], right[word], metric)
            score += components[word]
            updates += 1
    return {"rows": rows, "component_updates": updates,
            "occurrences": sum(map(len, occurrences.values())), "word_types": len(occurrences)}


def _read_sequence(path: Path) -> str:
    lines = [line.strip() for line in path.read_text().splitlines() if line.strip()]
    if sum(line.startswith(">") for line in lines) > 1:
        raise ValueError("expected one FASTA record, found multiple sequence headers")
    return "".join(line for line in lines if not line.startswith(">")).upper()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sequence", type=Path, help="one FASTA sequence or plain DNA")
    parser.add_argument("--k", type=int, default=3)
    parser.add_argument("--minimum-fragment", type=int, default=20)
    parser.add_argument("--metric", choices=["mean-variance", "mean-sd"], default="mean-variance")
    args = parser.parse_args()
    try:
        sequence = _read_sequence(args.sequence)
    except ValueError as error:
        parser.error(str(error))
    if args.k < 1 or args.minimum_fragment < 0:
        parser.error("k must be positive and minimum-fragment nonnegative")
    if set(sequence) - set("ACGT"):
        parser.error("input must contain only A,C,G,T")
    result = scan(sequence, args.k, args.metric)
    rows = [r for r in result.pop("rows") if args.minimum_fragment <= r["breakpoint"] <= len(sequence)-args.minimum_fragment]
    rows.sort(key=lambda r: (-r["score"], r["breakpoint"]))
    for r in rows:
        r["score"] = str(r["score"]) if isinstance(r["score"], Fraction) else r["score"]
    result.update(length=len(sequence), k=args.k, metric=args.metric,
                  interpretation="Exploratory discrepancy, not a recombination probability or p-value",
                  ranked_breakpoints=rows)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
