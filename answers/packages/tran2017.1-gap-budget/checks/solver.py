#!/usr/bin/env python3
"""Exact reference implementation of gap-slot morphing.

JSON stdin: {"source": ["-AC", "GGC"], "target": ["A-C", "GGC"],
             "p": 1, "d": 2}
Run with --demo for the manuscript's equal-total example.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations
import argparse
import json
import sys


def source_morph(m: int, n: int, r: Fraction) -> int:
    """Literal Algorithm 9. Random draws must lie in [0,1)."""
    if not (m >= 0 and n >= 0 and 0 <= r < 1):
        raise ValueError("sourceMorph requires nonnegative counts and 0 <= r < 1")
    amount = ((abs(n - m) + 1) * r.numerator) // r.denominator
    return m + ((n > m) - (n < m)) * amount


def source_merge(runs: list[int], n: int, merge_r: Fraction,
                 morph_r: Fraction | None = None) -> list[int]:
    """Literal prefix merge, with either shared or independent parameters."""
    if not runs or min(runs) < 1 or not 0 <= merge_r < 1:
        raise ValueError("positive nonempty run list and 0 <= merge_r < 1 required")
    if morph_r is None:
        morph_r = merge_r
    k = len(runs)
    q = max(1, (k * merge_r.numerator + merge_r.denominator - 1)
            // merge_r.denominator)
    return [source_morph(sum(runs[:q]), n, morph_r)] + runs[q:]


def exact_equal_total_maximum(total: int, count: int) -> dict:
    """Sharp common-parameter maximum over positive run lists and 0 <= r < 1."""
    if not (1 <= count <= total):
        raise ValueError("1 <= count <= total required")
    if count == 1:
        return {"maximum": total, "cut": 0, "runs": [total], "p": 0, "d": 1}
    q = min(count - 1, (total + 1) // 2)
    return {
        "maximum": total + q * (total - q + 1) // count,
        "cut": q,
        "runs": [1] * (count - 1) + [total - count + 1],
        "p": q,
        "d": count,
    }


def parse_row(row: str) -> tuple[str, list[tuple[int, int]]]:
    """Each gap run is located by the number of residues preceding it."""
    word: list[str] = []
    gaps: list[tuple[int, int]] = []
    pending = 0
    for char in row:
        if char == "-":
            pending += 1
        else:
            if pending:
                gaps.append((len(word), pending))
                pending = 0
            word.append(char)
    if pending:
        gaps.append((len(word), pending))
    return "".join(word), gaps


def events(a: list[tuple[int, int]], b: list[tuple[int, int]]):
    """Linear merge of two sorted, distinct, positive gap-run lists."""
    i = j = 0
    while i < len(a) or j < len(b):
        if j == len(b) or (i < len(a) and a[i][0] < b[j][0]):
            slot, mass = a[i]
            yield slot, mass, 0
            i += 1
        elif i == len(a) or b[j][0] < a[i][0]:
            slot, mass = b[j]
            yield slot, 0, mass
            j += 1
        else:
            yield a[i][0], a[i][1], b[j][1]
            i += 1
            j += 1


def interpolate_sparse(a: list[tuple[int, int]], b: list[tuple[int, int]],
                       p: int, d: int) -> list[tuple[int, int]]:
    if type(p) is not int or type(d) is not int or not (d > 0 and 0 <= p <= d):
        raise ValueError("d > 0 and 0 <= p <= d required")
    for rows in (a, b):
        if any(type(slot) is not int or type(mass) is not int or slot < 0 or mass <= 0 for slot, mass in rows):
            raise ValueError("nonnegative slots and positive masses required")
        if any(rows[i][0] >= rows[i + 1][0] for i in range(len(rows) - 1)):
            raise ValueError("slots must be strictly increasing")
    carry = 0
    result = []
    for slot, mass_a, mass_b in events(a, b):
        count, carry = divmod(carry + (d - p) * mass_a + p * mass_b, d)
        if count:
            result.append((slot, count))
    return result


def render_row(word: str, gaps: list[tuple[int, int]]) -> str:
    if any(slot > len(word) for slot, _ in gaps):
        raise ValueError("gap slot beyond word boundary")
    pieces: list[str] = []
    last = 0
    for slot, count in gaps:
        pieces.append(word[last:slot])
        pieces.append("-" * count)
        last = slot
    pieces.append(word[last:])
    return "".join(pieces)


def interpolate_alignment(source: list[str], target: list[str], p: int, d: int) -> list[str]:
    if not source or len(source) != len(target):
        raise ValueError("source and target need the same positive number of rows")
    if not all(isinstance(x, str) for x in (*source, *target)):
        raise ValueError("expected string rows")
    if len({len(x) for x in source}) != 1 or len({len(x) for x in target}) != 1:
        raise ValueError("each input alignment must have equal-width rows")
    result = []
    for row_a, row_b in zip(source, target):
        word_a, gaps_a = parse_row(row_a)
        word_b, gaps_b = parse_row(row_b)
        if word_a != word_b:
            raise ValueError("corresponding rows must have the same ungapped word")
        result.append(render_row(word_a, interpolate_sparse(gaps_a, gaps_b, p, d)))
    expected = ((d - p) * len(source[0]) + p * len(target[0])) // d
    if any(len(row) != expected for row in result):
        raise AssertionError("common-width invariant failed")
    return result


def layouts(words, width):
    """Iterate placements in lexicographic order of occupied columns."""
    if type(width) is not int or width < 0 or any("-" in x for x in words):
        raise ValueError("require nonnegative width and ungapped words")
    if any(len(x) > width for x in words):
        return
    # Keep a single path in the product of row choices.
    depth = 0
    path = [None] * len(words)
    stack = []
    while depth >= 0:
        if depth == len(words):
            yield tuple(path)
            depth -= 1
            continue
        word = words[depth]
        if len(stack) == depth:
            stack.append(combinations(range(width), len(word)))
        positions = next(stack[-1], None)
        if positions is None:
            stack.pop()
            depth -= 1
            continue
        row = ["-"] * width
        for i, letter in zip(positions, word):
            row[i] = letter
        path[depth] = "".join(row)
        depth += 1


def sweep(words, cap):
    """Probe each width and raw alignment within the cap exactly once."""
    words = tuple(words)
    if type(cap) is not int or cap < 0 or any("-" in x for x in words):
        raise ValueError("require nonnegative cap and ungapped words")
    for width in range(max(map(len, words), default=0), cap + 1):
        for rows in layouts(words, width):
            yield width, rows


def block_best(rows, indices, score):
    """Maximize a total ordered score while fixing the complementary rows."""
    rows, indices = tuple(rows), tuple(indices)
    if not rows or len(set(map(len, rows))) != 1:
        raise ValueError("require a nonempty rectangular alignment")
    if any(type(i) is not int or not 0 <= i < len(rows) for i in indices) or len(set(indices)) != len(indices):
        raise ValueError("select distinct row indices")
    words = [rows[i].replace("-", "") for i in indices]
    winner, value = rows, score(rows)
    trial = list(rows)
    for proposal in layouts(words, len(rows[0])):
        for i, row in zip(indices, proposal):
            trial[i] = row
        candidate = tuple(trial)
        here = score(candidate)
        if here > value:
            winner, value = candidate, here
    return winner


def search(particles, cap, score, draws):
    """Yield the archive after each swarm iteration and a fresh probe.

    Each iteration uses one (personal, social, blend) triple of rational
    pairs from draws. The caller can stop early by truncating the iterator.
    """
    current = [tuple(rows) for rows in particles]
    if not current or not current[0] or type(cap) is not int or cap < 0:
        raise ValueError("provide a swarm, a nonempty row family and a cap")
    words = tuple(x.replace("-", "") for x in current[0])
    for rows in current:
        if (tuple(x.replace("-", "") for x in rows) != words or
                len(set(map(len, rows))) != 1 or len(rows[0]) > cap):
            raise ValueError("incompatible starting alignment")
    personal = current.copy()
    winner = max(personal, key=score)
    for (_, probe), (rp, rg, blend) in zip(sweep(words, cap), draws):
        for i, rows in enumerate(current):
            a = interpolate_alignment(rows, personal[i], *rp)
            b = interpolate_alignment(rows, winner, *rg)
            current[i] = tuple(interpolate_alignment(a, b, *blend))
            if score(current[i]) > score(personal[i]):
                personal[i] = current[i]
        winner = max((winner, *personal, probe), key=score)
        yield winner


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--demo", action="store_true")
    args = parser.parse_args()
    if args.demo:
        request = {"source": ["-A-------C", "GGGGGGGGGG"],
                   "target": ["--------AC", "GGGGGGGGGG"], "p": 1, "d": 2}
    else:
        request = json.load(sys.stdin)
    output = interpolate_alignment(request["source"], request["target"],
                                   request["p"], request["d"])
    print(json.dumps({"alignment": output, "width": len(output[0]),
                      "source_width": len(request["source"][0]),
                      "target_width": len(request["target"][0])}, indent=2))


if __name__ == "__main__":
    main()
