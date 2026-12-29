"""Check exact survival formulas and run a calibrated test on simulated triplets."""

from bisect import bisect_right
from fractions import Fraction
from itertools import combinations
from math import exp, isfinite, log, sqrt
from random import Random
import json


def determinant(first, second, early, late):
    return first[early] * second[late] - first[late] * second[early]


def exact_families():
    pair_count = 0
    for a, b, g in ((1, 2, 5), (1, 4, 7), (3, 3, 7)):
        for recipient in ("A", "B", "C"):
            for gamma in map(Fraction, ("0.1", "0.4", "0.9")):
                for sharp_rate in (2, 3, 5):
                    pairs = list(combinations("ABC", 2))
                    times = list(range(g + 7))
                    j = {t: Fraction(1, sharp_rate ** (max(t - b, 0))) for t in times}
                    ghost = {t: Fraction(1) if t <= g else j[t] / j[g] for t in times}
                    full = {}
                    baseline = {}
                    for pair in pairs:
                        ordinary = a if pair == ("A", "B") else b
                        baseline[pair] = {t: Fraction(1, 2 ** (max(min(t, b) - ordinary, 0))) * j[t]
                                          for t in times}
                        full[pair] = {
                            t: ((1 - gamma) * baseline[pair][t] + gamma * ghost[t]
                                if recipient in pair else baseline[pair][t])
                            for t in times
                        }
                    onsets = {p: min(t for t in times if table[t] < 1) - 1
                              for p, table in full.items()}
                    assert onsets[("A", "B")] == a and max(onsets.values()) == b
                    for t in range(b + 1, len(times)):
                        ratios = {p: full[p][t] / full[p][b] for p in pairs}
                        assert min(ratios.values()) == j[t]
                        assert {p for p, v in ratios.items() if v > j[t]} == {p for p in pairs if recipient in p}
                    affected = next(p for p in pairs if recipient in p and onsets[p] == b)
                    unadmixed = next(p for p in pairs if recipient not in p)
                    ratio_curve = [full[affected][t] / j[t] for t in times]
                    plateau = next(t for t in range(b + 1, len(times)) if ratio_curve[t] == ratio_curve[-1])
                    assert plateau == g
                    at = b + 1
                    assert (full[affected][at] - j[at]) / (1 - j[at]) == gamma
                    for early, late in combinations(range(b, g + 1), 2):
                        assert determinant(baseline[unadmixed], baseline[affected], early, late) == 0
                        assert determinant(full[unadmixed], full[affected], early, late) == (
                            baseline[unadmixed][b] * gamma * (j[early] - j[late])
                        )
                        pair_count += 1
    return pair_count


def calibrated_test(dates, alpha, error_bound=0.0, hazard_cap=None, outliers=0):
    """Return the cross-pair test result, threshold, and extremizing times and pairs."""
    if not 0 < alpha < 1:
        raise ValueError("alpha must lie strictly between zero and one")
    if not isfinite(error_bound) or error_bound < 0:
        raise ValueError("error_bound must be a finite nonnegative number")
    if error_bound > 0 and (hazard_cap is None or not isfinite(hazard_cap) or not hazard_cap > 0):
        raise ValueError("nonzero date error requires a finite positive hazard_cap")
    pairs = tuple(dates)
    unique = {frozenset(pair) for pair in pairs}
    taxa = frozenset().union(*unique)
    if len(taxa) < 3 or len(unique) != len(pairs) or unique != {
        frozenset(pair) for pair in combinations(taxa, 2)
    }:
        raise ValueError("provide every unordered pair of at least three taxa exactly once")
    tables = [sorted(dates[p]) for p in pairs]
    m = len(tables[0])
    if not isinstance(outliers, int) or not 0 <= 2 * outliers < m:
        raise ValueError("outliers must be a nonnegative integer smaller than half the locus count")
    if any(len(row) != m or any(not isfinite(t) for t in row) for row in tables):
        raise ValueError("provide the same positive number of finite dates for each pair")

    early = max(row[outliers] for row in tables) + error_bound
    delta = sqrt(log(2 * len(pairs) / alpha) / (2 * m))
    threshold = 4 * (delta + (hazard_cap or 0) * error_bound + outliers / m)
    ratios_at_early = [(m - bisect_right(row, early)) / m for row in tables]
    candidates = sorted({t for row in tables for t in row if t >= early} | {early})
    best = 0.0
    witness = None
    pair_indices = list(combinations(range(len(pairs)), 2))
    for late in candidates:
        later = [(m - bisect_right(row, late)) / m for row in tables]
        for i, j in pair_indices:
            value = abs(ratios_at_early[i] * later[j] - later[i] * ratios_at_early[j])
            if value > best:
                best = value
                witness = {"pairs": [pairs[i], pairs[j]], "early": early, "late": late}
    return {"reject_pure": best > threshold, "statistic": best, "threshold": threshold, "witness": witness}


def timed_triplet(rng, recipient, gamma, a, b, g, hazard):
    pairs = list(combinations("ABC", 2))
    follows_ghost = recipient is not None and rng.random() < gamma
    if follows_ghost:
        first_pair = tuple(t for t in "ABC" if t != recipient)
        early = a if first_pair == ("A", "B") else b
        all_join = g
    else:
        first_pair = ("A", "B")
        early = a
        all_join = b
    first = early + rng.expovariate(hazard)
    if first < all_join:
        last = all_join + rng.expovariate(hazard)
    else:
        first = all_join + (first - all_join) / 3
        first_pair = rng.choice(pairs)
        last = first + rng.expovariate(hazard)
    return {pair: first if pair == first_pair else last for pair in pairs}


def finite_examples():
    results = {}
    hazard = 0.65
    h = 0.003
    for choice, recipient in enumerate((None, "A", "B", "C")):
        rng = Random(201303 + choice)
        reported = {p: [] for p in combinations("ABC", 2)}
        for locus in range(5000):
            dates = timed_triplet(rng, recipient, 0.73, 1.0, 1.4, 5.0, hazard)
            for pair, value in dates.items():
                observed = value + rng.uniform(-h, h)
                if locus < 15:
                    observed = 0.0
                reported[pair].append(observed)
        result = calibrated_test(reported, 0.03, h, hazard, outliers=15)
        assert result["reject_pure"] == (recipient is not None)
        results["pure" if recipient is None else "recipient_" + recipient] = {
            "reject": result["reject_pure"],
            "statistic": round(result["statistic"], 4),
            "threshold": round(result["threshold"], 4),
        }
    return results


if __name__ == "__main__":
    print(json.dumps({
        "exact_marginal_determinants": exact_families(),
        "sampled_triplets_with_date_error_and_outliers": finite_examples(),
    }, indent=2, sort_keys=True))
