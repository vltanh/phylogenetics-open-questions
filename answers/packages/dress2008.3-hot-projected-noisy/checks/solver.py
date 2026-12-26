"""Exact projected Noisy filtering of the pairs shared by two HoT orientations."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import comb
import json
import sys


def changes(word):
    return sum(a != b for a, b in zip(word, word[1:] + word[:1]))


def binary_histogram(a, b, choose=comb):
    n = a + b
    histogram = [0] * (n + 1)
    if not a or not b:
        histogram[0] = 1
    else:
        for runs in range(1, min(a, b) + 1):
            histogram[2 * runs] = n * choose(a - 1, runs - 1) * choose(b - 1, runs - 1) // runs
    return histogram


def multistate_histograms(limits):
    """Count labeled words by multiplicity vector and number of cyclic changes."""
    size = len(limits)
    linear = {(0,) * size: {}}
    cyclic = {(0,) * size: (1,)}
    for counts in product(*(range(n + 1) for n in limits)):
        n = sum(counts)
        if n == 0:
            continue
        table = defaultdict(int)
        for last, amount in enumerate(counts):
            if amount == 0:
                continue
            if n == 1:
                table[last, last, 0] = 1
                continue
            previous = counts[:last] + (amount - 1,) + counts[last + 1:]
            for (first, previous_last, breaks), mass in linear[previous].items():
                table[first, last, breaks + (previous_last != last)] += mass
        linear[counts] = table
        histogram = [0] * (n + 1)
        for (first, last, breaks), mass in table.items():
            histogram[breaks + (first != last)] += mass
        cyclic[counts] = histogram
    return cyclic


def tail(histogram, breakpoint_count):
    return Fraction(sum(histogram[breakpoint_count + 1:]), sum(histogram))


@dataclass(frozen=True)
class Trace:
    position: int
    parent: "Trace | None"


def best_projected(word, cutoff):
    """Return positions of a largest qualifying subsequence and its exact score."""
    symbols = tuple(sorted(set(word)))
    if len(symbols) < 2:
        return (), Fraction(0)
    index = {state: i for i, state in enumerate(symbols)}
    limits = tuple(word.count(state) for state in symbols)
    if len(symbols) == 2:
        bound = min(limits)
        coefficients = [[0] * (bound + 1) for _ in range(len(word) + 1)]
        coefficients[0][0] = 1
        for n in range(1, len(word) + 1):
            coefficients[n][0] = 1
            for k in range(1, min(n, bound) + 1):
                coefficients[n][k] = coefficients[n - 1][k - 1] + coefficients[n - 1][k]
        histograms = None
    else:
        histograms = multistate_histograms(limits)
    states = {}
    for position, symbol in enumerate(word):
        k = index[symbol]
        updated = dict(states)
        singleton = tuple(int(i == k) for i in range(len(symbols)))
        if (singleton, k, k) not in updated:
            updated[singleton, k, k] = 0, Trace(position, None)
        for (counts, first, last), (breaks, trace) in states.items():
            new_counts = counts[:k] + (counts[k] + 1,) + counts[k + 1:]
            state = new_counts, first, k
            cost = breaks + (last != k)
            if state not in updated or cost < updated[state][0]:
                updated[state] = cost, Trace(position, trace)
        states = updated

    least = {}
    for (counts, first, last), (breaks, trace) in states.items():
        cyclic = breaks + (first != last)
        if counts not in least or cyclic < least[counts][0]:
            least[counts] = cyclic, trace

    best_size = 0
    best_score = Fraction(0)
    best_trace = None
    for counts, (breaks, trace) in least.items():
        size = sum(counts)
        if size < best_size:
            continue
        if histograms is None:
            histogram = binary_histogram(*counts, choose=lambda n, k: coefficients[n][k])
        else:
            histogram = histograms[counts]
        q = tail(histogram, breaks)
        if q >= cutoff and (size, q) > (best_size, best_score):
            best_size, best_score, best_trace = size, q, trace

    positions = []
    while best_trace is not None:
        positions.append(best_trace.position)
        best_trace = best_trace.parent
    return tuple(reversed(positions)), best_score


def identify(rows):
    """Return the column index and state of every labeled ungapped coordinate."""
    if len({len(row) for row in rows}) > 1:
        raise ValueError("Each alignment must be rectangular")
    result = {}
    for i, row in enumerate(rows):
        position = 0
        for col, state in enumerate(row):
            if state != "-":
                result[i, position] = col, state
                position += 1
    return result


def canonical_cycle(cycle, rows):
    if sorted(cycle) != list(range(rows)):
        raise ValueError("The circle must visit each row exactly once")
    if not cycle:
        return ()
    cycle = tuple(cycle)
    start = cycle.index(0)
    order = cycle[start:] + cycle[:start]
    return min(order, (order[0],) + tuple(reversed(order[1:])))


def projected_core(heads, tails_reversed_input, cycle, cutoff=Fraction(4, 5)):
    """Combine heads with an alignment of the reversed sequences."""
    cutoff = Fraction(cutoff)
    if not 0 < cutoff <= 1:
        raise ValueError("The Noisy threshold must satisfy 0 < cutoff <= 1")
    if len(heads) != len(tails_reversed_input):
        raise ValueError("The two alignments must use identical row identifiers")
    h = identify(heads)
    t = identify(tuple(row[::-1] for row in tails_reversed_input))
    if h.keys() != t.keys() or any(h[x][1] != t[x][1] for x in h):
        raise ValueError("Normalized alignments must represent the same ungapped rows")
    order = {taxon: i for i, taxon in enumerate(canonical_cycle(cycle, len(heads)))}
    classes = defaultdict(list)
    for x in h:
        classes[h[x][0], t[x][0]].append(x)
    columns = []
    for (i, j), observed in classes.items():
        residues = sorted(observed, key=lambda x: order[x[0]])
        word = tuple(h[x][1] for x in residues)
        positions, q = best_projected(word, cutoff)
        if positions:
            selected = tuple(sorted(residues[k] for k in positions))
            columns.append((i + j, selected, q))
    columns.sort()
    matrix = [["-"] * len(columns) for _ in heads]
    evidence = []
    for i, (_, selected, q) in enumerate(columns):
        for row, position in selected:
            matrix[row][i] = h[row, position][1]
        evidence.append({"residues": selected, "noisy_q": str(q)})
    return {"masked_rows": ["".join(row) for row in matrix],
            "columns": evidence,
            "shared_pairs": sum(comb(len(c["residues"]), 2) for c in evidence)}


if __name__ == "__main__":
    request = json.load(sys.stdin)
    result = projected_core(request["heads"], request["tails"], request["cycle"],
                            request.get("cutoff", "4/5"))
    json.dump(result, sys.stdout, indent=2)
    print()
