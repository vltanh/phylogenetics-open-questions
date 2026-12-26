"""Verify exact max-alphabet examples using integer counts and rational comparisons."""
from fractions import Fraction
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path


def equality_patterns(size):
    """Yield one restricted-growth string for each partition of the positions."""
    labels = [0] * size

    def extend(index, blocks):
        if index == size:
            yield tuple(labels), blocks
            return
        for label in range(blocks + 1):
            labels[index] = label
            yield from extend(index + 1, max(blocks, label + 1))

    yield from extend(1, 1)


def row_mask(first, second):
    return tuple(sum((letter == other) << index
                     for index, other in enumerate(second))
                 for letter in first)


def scores_by_gap(rows):
    """Keep the most matches for every possible number of diagonal steps."""
    n = len(rows)
    dp = [[[-1] * (n + 1) for _ in range(n + 1)] for _ in range(n + 1)]
    dp[0][0][0] = 0
    for i in range(n + 1):
        for j in range(n + 1):
            for pairs in range(min(i, j) + 1):
                matches = dp[i][j][pairs]
                if matches < 0:
                    continue
                if i < n:
                    dp[i + 1][j][pairs] = max(dp[i + 1][j][pairs], matches)
                if j < n:
                    dp[i][j + 1][pairs] = max(dp[i][j + 1][pairs], matches)
                if i < n and j < n:
                    matches += (rows[i] >> j) & 1
                    dp[i + 1][j + 1][pairs + 1] = max(
                        dp[i + 1][j + 1][pairs + 1], matches
                    )
    return tuple(reversed(dp[n][n]))


@cache
def region_count(rows):
    best = scores_by_gap(rows)
    count = 0
    for gaps, matches in enumerate(best):
        lower = max(
            (Fraction(matches - best[other], gaps - other)
             for other in range(gaps + 1, len(best))),
            default=Fraction(-1),
        )
        lower = max(lower, -1)
        upper_bounds = [Fraction(matches - best[other], gaps - other)
                        for other in range(gaps)]
        if not upper_bounds or lower < min(upper_bounds):
            count += 1
    return count


def brute_region_count(rows):
    """Enumerate all match/mismatch diagonal pairings and probe every interval."""
    n = len(rows)
    summaries = set()
    for pairs in range(n + 1):
        choices = list(combinations(range(n), pairs))
        for first, second in product(choices, repeat=2):
            matches = sum((rows[i] >> j) & 1 for i, j in zip(first, second))
            summaries.add((n - pairs, matches))
    crossings = {Fraction(-1)}
    for (gaps, matches), (other_gaps, other_matches) in combinations(summaries, 2):
        if gaps != other_gaps:
            crossing = Fraction(matches - other_matches, gaps - other_gaps)
            if crossing > -1:
                crossings.add(crossing)
    crossings = sorted(crossings)
    probes = [(left + right) / 2 for left, right in zip(crossings, crossings[1:])]
    probes.append(crossings[-1] + 1)
    return len({max(summaries, key=lambda row: row[1] - probe * row[0])
                for probe in probes})


def partition_totals(n):
    totals = [0] * (2 * n + 1)
    counts = [0] * (2 * n + 1)
    for labels, blocks in equality_patterns(2 * n):
        totals[blocks] += region_count(row_mask(labels[:n], labels[n:]))
        counts[blocks] += 1
    return totals, counts


def expected(n, alphabet, totals):
    assignments = 1
    numerator = 0
    for blocks in range(1, min(alphabet, 2 * n) + 1):
        assignments *= alphabet - blocks + 1
        numerator += assignments * totals[blocks]
    return Fraction(numerator, alphabet ** (2 * n))


def maximizers(n, totals):
    witness = 2
    while expected(n, witness, totals) <= 2:
        witness *= 2
    cutoff = (n * n) // (expected(n, witness, totals) - 2)
    best = max(expected(n, alphabet, totals) for alphabet in range(2, cutoff + 1))
    maxima = [alphabet for alphabet in range(2, cutoff + 1)
              if expected(n, alphabet, totals) == best]
    return maxima, best, cutoff, witness


def verify():
    exhaustive_mask_count = 0
    for n in range(1, 4):
        for rows in product(range(2**n), repeat=n):
            assert region_count(rows) == brute_region_count(rows)
            exhaustive_mask_count += 1

    cases = []
    for n in range(3, 6):
        totals, counts = partition_totals(n)
        for q in (2, 3) if n == 3 else (2,):
            labeled_total = sum(region_count(row_mask(word[:n], word[n:]))
                                for word in product(range(q), repeat=2 * n))
            assert expected(n, q, totals) == Fraction(labeled_total, q**(2*n))
        assert totals[-1] == 2 and counts[-1] == 1
        assert totals[-2] - (2*n) * (2*n-1) == n*(n-1)-2
        maxima, best, cutoff, witness = maximizers(n, totals)
        cases.append({
            "length": n,
            "maximizing_alphabets": maxima,
            "maximum_mean": str(best),
            "search_cutoff": cutoff,
            "cutoff_witness": witness,
            "partitions": sum(counts),
            "totals_by_block_count": totals,
        })
    return {"independent_mask_checks": exhaustive_mask_count, "cases": cases}


if __name__ == "__main__":
    results = verify()
    path = Path(__file__).with_name("results.json")
    text = json.dumps(results, indent=2) + "\n"
    if path.exists():
        assert path.read_text() == text
    else:
        path.write_text(text)
    print(text, end="")
