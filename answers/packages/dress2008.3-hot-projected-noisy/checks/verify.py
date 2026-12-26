#!/usr/bin/env python3
"""Cross-check exact scores and retained coordinates against literal enumeration."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb
from random import Random

from solver import binary_histogram, best_projected, multistate_histograms, projected_core


def literal_changes(word):
    if not word:
        return 0
    return sum(word[i] != word[(i + 1) % len(word)] for i in range(len(word)))


@cache
def literal_histogram(state_multiset):
    left = Counter(state_multiset)
    histogram = Counter()
    candidate = []

    def visit():
        if len(candidate) == len(state_multiset):
            histogram[literal_changes(candidate)] += 1
            return
        for symbol in left:
            if left[symbol]:
                left[symbol] -= 1
                candidate.append(symbol)
                visit()
                candidate.pop()
                left[symbol] += 1

    visit()
    return histogram


def literal_score(word):
    sites = literal_histogram(tuple(sorted(word)))
    b = literal_changes(word)
    return Fraction(sum(mult for breaks, mult in sites.items() if breaks > b), sum(sites.values()))


def subsets(word):
    for length in range(2, len(word) + 1):
        for positions in combinations(range(len(word)), length):
            yield positions, tuple(word[i] for i in positions)


def best_literal(word, cutoff):
    best = (0, Fraction(0))
    for positions, subword in subsets(word):
        q = literal_score(subword)
        if q >= cutoff:
            best = max(best, (len(positions), q))
    return best


def literal_columns(rows):
    positions = [0] * len(rows)
    columns = []
    for chars in zip(*rows, strict=True):
        residues = []
        for row, char in enumerate(chars):
            if char != "-":
                residues.append((row, positions[row]))
                positions[row] += 1
        if residues:
            columns.append(frozenset(residues))
    return columns


def pairs(columns):
    return {frozenset(pair) for column in columns for pair in combinations(column, 2)}


def random_alignment(sequences, rng):
    positions = [0] * len(sequences)
    columns = []
    while available := [i for i, row in enumerate(sequences) if positions[i] < len(row)]:
        emitted = set(rng.sample(available, rng.randint(1, len(available))))
        columns.append([row[positions[i]] if i in emitted else "-"
                        for i, row in enumerate(sequences)])
        for i in emitted:
            positions[i] += 1
    return tuple("".join(row) for row in zip(*columns, strict=True))


def check_histograms():
    for a in range(7):
        for b in range(7):
            expected = literal_histogram(("A",) * a + ("C",) * b)
            assert {k: v for k, v in enumerate(binary_histogram(a, b)) if v} == expected
    tables = multistate_histograms((2, 2, 2, 2))
    for counts, actual in tables.items():
        word = tuple(state for state, n in zip("ACGT", counts, strict=True) for _ in range(n))
        assert {k: v for k, v in enumerate(actual) if v} == literal_histogram(word)
    print("49 binary and 81 four-state histograms match literal shuffle counts")


def check_subcolumns():
    cases = 0
    for n in range(1, 8):
        for word in product("AC", repeat=n):
            for cutoff in (Fraction(1, 5), Fraction(1, 2), Fraction(4, 5)):
                position, score = best_projected(word, cutoff)
                assert (len(position), score) == best_literal(word, cutoff)
                assert score == literal_score(tuple(word[i] for i in position))
                cases += 1
    rng = Random(211)
    for _ in range(120):
        word = tuple(rng.choices("ACGT", k=rng.randint(3, 9)))
        cutoff = rng.choice((Fraction(1, 5), Fraction(1, 2), Fraction(4, 5)))
        positions, score = best_projected(word, cutoff)
        assert (len(positions), score) == best_literal(word, cutoff)
        cases += 1
    print(f"{cases} binary and multistate subsequence cases match exhaustive search")


def check_profiles():
    rng = Random(821)
    for _ in range(100):
        sequences = tuple("".join(rng.choices("ACG", k=rng.randint(1, 4)))
                          for _ in range(rng.randint(2, 8)))
        heads, normalized_tails = (random_alignment(sequences, rng) for _ in range(2))
        tails = tuple(row[::-1] for row in normalized_tails)
        cycle = list(range(len(sequences)))
        rng.shuffle(cycle)
        cutoff = rng.choice((Fraction(1, 5), Fraction(1, 2)))
        result = projected_core(heads, tails, cycle, cutoff)
        swapped = projected_core(normalized_tails, tuple(row[::-1] for row in heads), cycle, cutoff)
        rotated = projected_core(heads, tails, cycle[1:] + cycle[:1], cutoff)
        reflected = projected_core(heads, tails, cycle[::-1], cutoff)
        assert result == swapped == rotated == reflected

        h, t = literal_columns(heads), literal_columns(normalized_tails)
        shared_pairs = pairs(h) & pairs(t)
        classes = {left & right for left in h for right in t if left & right}
        position = {row: k for k, row in enumerate(cycle)}
        expected = 0
        for segment in classes:
            order = sorted(segment, key=lambda x: position[x[0]])
            word = tuple(sequences[r][j] for r, j in order)
            length, _ = best_literal(word, cutoff)
            expected += comb(length, 2)
        assert result["shared_pairs"] == expected
        assert pairs(column["residues"] for column in result["columns"]) <= shared_pairs

        row_positions = defaultdict(list)
        for column in result["columns"]:
            for r, p in column["residues"]:
                row_positions[r].append(p)
        assert all(a == sorted(set(a)) for a in row_positions.values())
        assert all(Fraction(column["noisy_q"]) == literal_score(
            tuple(sequences[r][j] for r, j in sorted(column["residues"],
                                                      key=lambda x: position[x[0]])))
                   for column in result["columns"])
    print("100 alignment pairs checked for exact pair credit, row order and swap/circle invariance")


def check_witnesses():
    chars = tuple("C" if i in {0, 1, 12, 13} else "A" for i in range(24))
    heads = tuple(c + c for c in chars)
    normalized = tuple(c + c + "-" if i < 12 else "-" + c + c for i, c in enumerate(chars))
    assert not (set(literal_columns(heads)) & set(literal_columns(normalized)))
    result = projected_core(heads, tuple(row[::-1] for row in normalized), list(range(24)))
    assert result["shared_pairs"] == 264
    assert len(result["columns"]) == 4
    assert all(column["noisy_q"] == "9/11" for column in result["columns"])

    # A head/tail-identical column has q=0, but removing its separating
    # zero leaves a largest acceptable 11-row subcolumn at q=4/5.
    single = tuple("C" if i in {0, 2} else "A" for i in range(12))
    assert literal_score(single) == 0
    common = projected_core(single, single, list(range(12)))
    assert common["shared_pairs"] == 55
    assert common["columns"][0]["noisy_q"] == "4/5"
    assert (1, 0) not in common["columns"][0]["residues"]
    print("24-row overlapping-column witness retains 264 shared pairs; 12-row salvage retains 55")


if __name__ == "__main__":
    check_histograms()
    check_subcolumns()
    check_profiles()
    check_witnesses()
