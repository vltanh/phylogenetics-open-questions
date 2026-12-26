"""Enumerate ambiguity at the affine sum-of-pairs bound in anchored windows."""

import argparse
from fractions import Fraction
from itertools import accumulate
import json
from pathlib import Path


def deletion_starts(reference, row):
    """Inclusive interval of starts for deleting one block from reference."""
    n = len(row)
    if n > len(reference):
        raise ValueError("the reference must be a longest row")
    prefix = 0
    while prefix < n and reference[prefix] == row[prefix]:
        prefix += 1
    suffix = 0
    while suffix < n and reference[-1-suffix] == row[-1-suffix]:
        suffix += 1
    return n - suffix, prefix


def envelope(lengths, bounds):
    """Componentwise least and greatest nested starts, if any."""
    if not lengths:
        return [], []
    lo, hi = zip(*bounds)
    prefix_lo = list(accumulate((a+g for a, g in zip(lo, lengths)), max))
    prefix_hi = list(accumulate(hi, min))
    suffix_lo = list(accumulate(reversed(lo), max))[::-1]
    suffix_hi = list(accumulate((a+g for a, g in reversed(list(zip(hi, lengths)))), min))[::-1]
    least = [max(a-g, b) for a, b, g in zip(prefix_lo, suffix_lo, lengths)]
    greatest = [min(a, b-g) for a, b, g in zip(prefix_hi, suffix_hi, lengths)]
    if any(a > b for a, b in zip(least, greatest)):
        return None
    return least, greatest


def range_sum(prefix, lo, hi):
    """Sum an inclusive range of a zero-extended list."""
    lo, hi = max(0, lo), min(len(prefix)-2, hi)
    return prefix[hi+1] - prefix[lo] if lo <= hi else 0


def forward(lengths, weights):
    prefix_weights = []
    for j, row in enumerate(weights):
        if j == 0:
            prefix_weights.append(row.copy())
            continue
        totals = list(accumulate(prefix_weights[-1], initial=0))
        width = lengths[j] - lengths[j-1]
        prefix_weights.append([
            weight*range_sum(totals, start, start+width)
            for start, weight in enumerate(row)
        ])
    return prefix_weights


def suffix(lengths, weights):
    if not weights:
        return []
    backward = [None] * len(weights)
    backward[-1] = [1] * len(weights[-1])
    for j in reversed(range(len(weights)-1)):
        totals = list(accumulate(
            (w*b for w, b in zip(weights[j+1], backward[j+1])), initial=0
        ))
        width = lengths[j+1] - lengths[j]
        backward[j] = [
            range_sum(totals, start-width, start)
            for start in range(len(weights[j]))
        ]
    return backward


def unrank(lengths, counts, rank):
    """Zero-based lexicographic unranking in outer-to-inner start order."""
    total = sum(counts[-1]) if counts else 1
    if not 0 <= rank < total:
        raise ValueError(f"rank must be in [0, {total-1}]")
    starts = [0] * len(counts)
    for j in reversed(range(len(counts))):
        if j+1 == len(counts):
            lo, hi = 0, len(counts[j])-1
        else:
            lo = starts[j+1]
            hi = min(len(counts[j])-1, lo+lengths[j+1]-lengths[j])
        for s in range(lo, hi+1):
            size = counts[j][s]
            if rank < size:
                starts[j] = s
                break
            rank -= size
        else:
            raise RuntimeError("internal unranking inconsistency")
    return starts


def analyze(rows, start_weights=None, rank=0):
    """Analyze all alignments attaining the sum of pairwise upper bounds."""
    if not isinstance(rows, dict) or not rows:
        raise ValueError("provide a nonempty mapping of row names to ungapped strings")
    if any(not isinstance(row, str) or "-" in row or any(c.isspace() for c in row)
           for row in rows.values()):
        raise ValueError("windows must be ungapped strings without whitespace")
    reference_name = min(rows, key=lambda name: (-len(rows[name]), name))
    reference = rows[reference_name]
    n = len(reference)
    by_gap = {}
    for name, row in rows.items():
        by_gap.setdefault(n-len(row), []).append(name)
    for group in by_gap.values():
        if len({rows[name] for name in group}) > 1:
            return {"status": "pair_bound_unattainable", "reason": "different equal-length rows"}
    lengths = sorted(g for g in by_gap if g)
    bounds = [deletion_starts(reference, rows[by_gap[g][0]]) for g in lengths]
    support = envelope(lengths, bounds)
    if support is None:
        return {
            "status": "pair_bound_unattainable",
            "reason": "no nested starts consistent with all row strings",
            "individual_start_intervals": {str(g): v for g, v in zip(lengths, bounds)},
        }
    least, greatest = support
    uniform = [[int(lo <= s <= hi) for s in range(n-g+1)]
               for g, (lo, hi) in zip(lengths, bounds)]
    counts = forward(lengths, uniform)
    total = sum(counts[-1]) if counts else 1
    exemplar = unrank(lengths, counts, rank)

    weights = uniform
    front = counts
    if start_weights is not None:
        if not isinstance(start_weights, dict):
            raise ValueError("start_weights must map gap lengths to start-weight mappings")
        weights = [list(map(Fraction, row)) for row in uniform]
        for g, table in start_weights.items():
            if not isinstance(table, dict) or int(g) not in lengths:
                raise ValueError("weights must name existing positive gap-length groups")
            j = lengths.index(int(g))
            for start, weight in table.items():
                s, value = int(start), Fraction(str(weight))
                if not 0 <= s < len(weights[j]) or not uniform[j][s] or value < 0:
                    raise ValueError("weights must use admissible starts and be nonnegative")
                weights[j][s] = value
        front = forward(lengths, weights)
    mass = sum(front[-1]) if front else 1
    if mass == 0:
        raise ValueError("the weights give zero total mass to feasible alignments")
    back = suffix(lengths, weights)

    starts = {g: s for g, s in zip(lengths, exemplar)}
    gaps = []
    for j, g in enumerate(lengths):
        marginals = [
            Fraction(a*b, mass) for a, b in zip(front[j], back[j])
        ]
        cumulative = list(accumulate(marginals, initial=Fraction(0)))
        mask = [range_sum(cumulative, c-g+1, c) for c in range(n)]
        gaps.append({
            "rows": sorted(by_gap[g]),
            "gap_length": g,
            "start_support_all_optima": [least[j], greatest[j]],
            "start_probabilities": [str(p) for p in marginals],
            "gap_probability_by_reference_column": [str(p) for p in mask],
        })

    aligned = {}
    for name, row in rows.items():
        g = n-len(row)
        start = starts.get(g, n)
        aligned[name] = row[:start] + "-"*g + row[start:]
    return {
        "status": "pair_bound_attained",
        "reference": reference_name,
        "optimal_alignments": total,
        "rank": rank,
        "alignment": aligned,
        "groups": gaps,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--rank", type=int, default=0)
    args = parser.parse_args()
    try:
        data = json.loads(args.input.read_text())
        if not isinstance(data, dict):
            raise ValueError("provide an object with a rows mapping")
        print(json.dumps(analyze(data["rows"], data.get("start_weights"), args.rank), indent=2))
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
