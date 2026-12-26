"""Exact checks for the codon family and the histogram conditioning identity."""

import itertools
import json
from collections import Counter, deque
from fractions import Fraction
from pathlib import Path

BASES = "TCAG"
ALL_CODONS = tuple(map("".join, itertools.product(BASES, repeat=3)))
TRANSLATION = dict(zip(
    ALL_CODONS,
    "FFLLSSSSYY**CC*WLLLLPPPPHHQQRRRRIIIMTTTTNNKKSSRRVVVVAAAADDEEGGGG",
    strict=True,
))
SENSE = tuple(codon for codon in ALL_CODONS if TRANSLATION[codon] != "*")
PREFIXES = tuple(map("".join, itertools.product(BASES, repeat=2)))


def distance(codon, other):
    return sum(first != second for first, second in zip(codon, other, strict=True))


def block(codon):
    return codon[:2] + "T" if codon[2] in "TC" else codon


def verify_codon_family():
    neighbors = {c: {d for d in SENSE if distance(c, d) == 1} for c in SENSE}
    quotient = {block(c) for c in SENSE}
    assert len(SENSE) == 61 and len(quotient) == 45
    assert {c for c in ALL_CODONS if c not in SENSE} == {"TAA", "TAG", "TGA"}
    assert all(TRANSLATION[c] == TRANSLATION[block(c)] for c in SENSE)
    assert sum(map(len, neighbors.values())) == 2 * 263

    visited = {SENSE[0]}
    queue = deque(visited)
    while queue:
        new = neighbors[queue.popleft()] - visited
        visited.update(new)
        queue.extend(new)
    assert visited == set(SENSE)

    rate_vectors = [
        dict.fromkeys(PREFIXES, Fraction(1)),
        dict.fromkeys(PREFIXES, Fraction(1, 100)),
        dict.fromkeys(PREFIXES, Fraction(100)),
        {u: Fraction(i + 2, i + 1) for i, u in enumerate(PREFIXES)},
    ]
    for prefix in PREFIXES:
        rates = dict.fromkeys(PREFIXES, Fraction(1))
        rates[prefix] = Fraction(31, 10)
        rate_vectors.append(rates)

    quotient_rows = {}
    row_entries = 0
    for rates in rate_vectors:
        off_diagonal = {
            (c, d): (rates[c[:2]] if block(c) == block(d) else Fraction(1))
            for c in SENSE for d in neighbors[c]
        }
        assert all(rate > 0 and off_diagonal[d, c] == rate
                   for (c, d), rate in off_diagonal.items())
        assert all(rate == 1 for (c, d), rate in off_diagonal.items()
                   if TRANSLATION[c] != TRANSLATION[d])
        exit_rates = {c: sum(off_diagonal[c, d] for d in neighbors[c]) for c in SENSE}
        assert sum(exit_rates.values()) / 61 == 2 * (247 + sum(rates.values())) / 61
        for c in SENSE:
            row = {target: Fraction(0) for target in quotient}
            row[block(c)] = -exit_rates[c]
            for d in neighbors[c]:
                row[block(d)] += off_diagonal[c, d]
            assert row == quotient_rows.setdefault(block(c), row)
            row_entries += len(row)
    return len(rate_vectors), row_entries


def verify_histogram():
    # p includes both a fully supported case and impossible endpoint classes.
    cases = (
        ((1, 2, 3, 4), (3, 7, 0, 20)),
        ((0, 3, 2, 5), (0, 7, 8, 9)),
        ((0, 0, 10, 0), (0, 0, 21, 0)),
    )
    checked = 0
    for weights, marks in cases:
        p = tuple(Fraction(w, 10) for w in weights)
        m = tuple(Fraction(w, 10) for w in marks)
        for n in range(7):
            hist_mass = Counter()
            hist_moment = Counter()
            for f in itertools.product(range(4), repeat=n):
                hist = tuple(f.count(k) for k in range(4))
                mass = product(p[k] for k in f)
                moment = sum(
                    m[k] * product(p[h] for j, h in enumerate(f) if j != i)
                    for i, k in enumerate(f)
                )
                hist_mass[hist] += mass
                hist_moment[hist] += moment
            assert sum(hist_mass.values()) == 1
            for hist, mass in hist_mass.items():
                if mass:
                    assert hist_moment[hist] / mass == sum(
                        hist[k] * m[k] / p[k] for k in range(4) if p[k]
                    )
                    checked += 1
                else:
                    assert hist_moment[hist] == 0
    return checked


def product(values):
    result = Fraction(1)
    for value in values:
        result *= value
    return result


if __name__ == "__main__":
    vectors, row_entries = verify_codon_family()
    residues = sorted({TRANSLATION[c] for c in SENSE})
    minima = Counter(
        min(distance(c, d) for c in SENSE for d in SENSE
            if TRANSLATION[c] == a and TRANSLATION[d] == b)
        for a, b in itertools.product(residues, repeat=2)
    )
    assert set(minima) == set(range(4)) and minima[0] == len(residues) == 20
    results = {
        "codon_rate_vectors": vectors,
        "quotient_row_entries_checked": row_entries,
        "ordered_residue_pairs_by_minimum_distance": dict(sorted(minima.items())),
        "positive_mass_histograms_checked": verify_histogram(),
    }
    print(json.dumps(results, indent=2))
    assert results == {
        "codon_rate_vectors": 20,
        "quotient_row_entries_checked": 54_900,
        "ordered_residue_pairs_by_minimum_distance": {0: 20, 1: 150, 2: 202, 3: 28},
        "positive_mass_histograms_checked": 301,
    }
