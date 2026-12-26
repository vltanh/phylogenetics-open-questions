"""Check exact survival formulas and run a calibrated test on simulated triplets."""

from bisect import bisect_right
from fractions import Fraction
from itertools import combinations
from math import isfinite, log, sqrt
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


def mixture_checks():
    """Recover all positive masses from divided differences on a finite age grid."""
    pairs = list(combinations("ABCD", 2))
    grid = list(range(2, 11))
    curve = {t: Fraction(3, t*t-1) for t in grid}
    axis = {t: 1/curve[t]-1 for t in grid}
    weights = {3: Fraction(1, 8), 5: Fraction(1, 4), 9: Fraction(3, 8)}
    total = sum(weights.values())
    for v in "ABCD":
        base = {p: Fraction(3, 4) if p == ("A", "B") else Fraction(1) for p in pairs}
        K = {t: sum(w*curve[t]/curve[min(g, t)] for g, w in weights.items()) for t in grid}
        obs = {p: {t: (1-total)*base[p]*curve[t] + K[t] if v in p else base[p]*curve[t]
                   for t in grid} for p in pairs}
        j = {t: min(obs[p][t]/obs[p][2] for p in pairs) for t in grid}
        assert j == curve
        marked = [p for p in pairs if obs[p][3]/obs[p][2] > j[3]]
        assert set.intersection(*map(set, marked)) == {v}
        for p in marked:
            L = {t: obs[p][t]/j[t]-obs[p][2] for t in grid}
            slopes = [(L[b]-L[a])/(axis[b]-axis[a]) for a, b in zip(grid, grid[1:])]
            drops = {t: x-y for t, x, y in zip(grid[1:-1], slopes, slopes[1:]) if x != y}
            assert drops == weights
            for t in grid:
                assert (obs[p][t]-K[t])/(1-total) == base[p]*j[t]
        clean = next(p for p in pairs if v not in p)
        for p in marked:
            for s, t in combinations(grid, 2):
                late = determinant(obs[clean], obs[p], s, t)
                first = determinant(obs[clean], obs[p], 2, t)
                assert late >= first - base[clean]*total*(1-curve[s])
                assert late >= 0


def best_scan(tables, early):
    """Sweep the changes of each pair of empirical curves in integer units."""
    m = len(tables[0])
    initial = [bisect_right(row, early) for row in tables]
    best, witness = 0, None
    for a, b in combinations(range(len(tables)), 2):
        first, second = tables[a], tables[b]
        i, j = initial[a], initial[b]
        ia, jb = m-i, m-j
        while i < m or j < m:
            if j == m or (i < m and first[i] < second[j]):
                t = first[i]
            else:
                t = second[j]
            while i < m and first[i] <= t:
                i += 1
            while j < m and second[j] <= t:
                j += 1
            numerator = abs(ia*(m-j) - jb*(m-i))
            if numerator > best:
                best = numerator
                witness = a, b, t
    return best, witness


def check_scan():
    rng = Random(1710)
    for m in (1, 2, 5, 9, 16):
        for _ in range(20):
            tables = [sorted(rng.randrange(8) for _ in range(m)) for _ in range(6)]
            early = Fraction(rng.randrange(14), 2)
            times = {t for row in tables for t in row if t >= early} | {early}
            counts = [{t: sum(x > t for x in row) for t in times} for row in tables]
            exact = max(abs(determinant(a, b, early, t))
                        for a, b in combinations(counts, 2) for t in times)
            best, witness = best_scan(tables, early)
            assert best == exact
            if witness:
                a, b, t = witness
                assert best == abs(determinant(counts[a], counts[b], early, t))
            else:
                assert best == 0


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
    cost = hazard_cap * error_bound if error_bound else 0.0
    threshold = 4 * (delta + cost + outliers / m)
    numerator, indices = best_scan(tables, early)
    best, witness = numerator / (m*m), None
    if indices:
        i, j, late = indices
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


def profile_checks():
    """A continuous tail with unbounded support and an atom at transformed age two."""
    continuous, atom, eta = Fraction(1, 3), Fraction(1, 4), Fraction(1, 500)

    def tail(t):
        return continuous / (1+t)**2 + atom * (t < 2)

    def profile(t):
        # Integrate min(t,g) against density 2/(1+g)^3 and add the atomic contribution.
        below = 1 - 2/(1+t) + 1/(1+t)**2
        above = t/(1+t)**2
        return continuous*(below+above) + atom*min(t, 2)

    grid = [Fraction(i, 8) for i in range(41)] + [Fraction(200)]
    for a, b in combinations(grid, 2):
        slope = (profile(b)-profile(a))/(b-a)
        assert tail(b) <= slope <= tail(a)
        for error in (-eta, eta):
            measured = (profile(b)+error-profile(a)+error)/(b-a)
            assert tail(b)-2*eta/(b-a) <= measured <= tail(a)+2*eta/(b-a)
    center = Fraction(2)
    for k in (2, 10, 1000):
        step = Fraction(1, k)
        right = (profile(center+step)-profile(center))/step
        left = (profile(center)-profile(center-step))/step
        assert right == continuous/(3*(3+step))
        assert left == continuous/(3*(3-step)) + atom


if __name__ == "__main__":
    profile_checks()
    mixture_checks()
    check_scan()
    print(json.dumps({
        "exact_marginal_determinants": bool(exact_families()),
        "finite_mixture_and_scan": True,
        "sampled_triplets_with_date_error_and_outliers": finite_examples(),
    }, indent=2, sort_keys=True))
