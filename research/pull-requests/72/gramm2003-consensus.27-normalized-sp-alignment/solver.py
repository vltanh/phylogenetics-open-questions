#!/usr/bin/env python3
"""Exact SP-Hamming decision/optimization inside the normalized-cost band.

The returned optimum is exact whenever it is at most the supplied budget.
None means that no alignment within the budget exists. Input strings may be
any hashable tuples, including empty tuples; '-' is not reserved as a symbol.
"""
from collections import Counter
from itertools import product
import argparse
import json

GAP = None


def solve(strings, budget):
    if not isinstance(budget, int) or budget < 0:
        raise ValueError("budget must be a nonnegative integer")
    strings = [tuple(s) for s in strings]
    if any(x is None for s in strings for x in s):
        raise ValueError("None is reserved for a gap in the output")
    m = len(strings)
    if m <= 1:
        return {"cost": 0, "alignment": [list(s) for s in strings],
                "classes": m, "band": 0, "states": 1}
    frequencies = Counter(strings)
    words = list(frequencies)
    weights = [frequencies[s] for s in words]
    q = len(words)
    B = budget // (m - 1)
    if q == 1:
        return {"cost": 0, "alignment": [list(s) for s in strings],
                "classes": 1, "band": B, "states": 1}
    # Stronger than q <= 2B+1: all distinct-class pairs cost at least one.
    interclass = sum(weights[i] * weights[j]
                     for i in range(q) for j in range(i + 1, q))
    if interclass > budget:
        return None
    assert q <= 2 * B + 1
    lengths = tuple(map(len, words))
    if max(lengths) - min(lengths) > B:
        return None
    start = (0,) * q
    finish = lengths
    cap = budget + 1
    values = {start: 0}
    previous = {}
    masks = [tuple(i for i in range(q) if mask >> i & 1)
             for mask in range(1, 1 << q)]

    # Lexicographic coordinate order is topological: each step increments
    # a nonempty set of coordinates. No priority queue or state sorting.
    for first in range(lengths[0] + 1):
        ranges = [range(max(0, first - B), min(lengths[i], first + B) + 1)
                  for i in range(1, q)]
        for tail in product(*ranges):
            state = (first,) + tail
            current = values.get(state, cap)
            if current > budget:
                continue
            for selected in masks:
                if any(state[i] == lengths[i] for i in selected):
                    continue
                nxt = list(state)
                column = [GAP] * q
                for i in selected:
                    column[i] = words[i][state[i]]
                    nxt[i] += 1
                nxt = tuple(nxt)
                if max(nxt) - min(nxt) > B:
                    continue
                cost = sum(weights[i] * weights[j]
                           for i in range(q) for j in range(i + 1, q)
                           if column[i] != column[j])
                candidate = current + cost
                if candidate <= budget and candidate < values.get(nxt, cap):
                    values[nxt] = candidate
                    previous[nxt] = (state, column)
    if finish not in values:
        return None
    columns = []
    at = finish
    while at != start:
        at, col = previous[at]
        columns.append(col)
    columns.reverse()
    index = {s: i for i, s in enumerate(words)}
    rows = [[c[index[s]] for c in columns] for s in strings]
    return {"cost": values[finish], "alignment": rows,
            "classes": q, "band": B, "states": len(values)}


def score(rows):
    if not rows:
        return 0
    if len({len(r) for r in rows}) != 1:
        raise ValueError("ragged alignment")
    return sum(a != b for i, row in enumerate(rows)
               for other in rows[i + 1:] for a, b in zip(row, other))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("budget", type=int)
    parser.add_argument("strings", nargs="*")
    args = parser.parse_args()
    print(json.dumps(solve(args.strings, args.budget), indent=2))
