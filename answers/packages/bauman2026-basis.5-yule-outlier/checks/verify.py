"""Cross-check finite calibration against uniform leaf-splitting histories."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import factorial, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from yule import (Mahalanobis, clades, daughters, exact_law, exact_tail,
                  moments_from_law, moments_from_splits, tree_profile)


def leaf_splits(tree):
    """Each result comes from choosing a specific leaf in this plane tree."""
    if tree is None:
        yield (None, None)
        return
    a, b = tree
    for child in leaf_splits(a):
        yield child, b
    for child in leaf_splits(b):
        yield a, child


def histories(n):
    if n == 1:
        yield None
    else:
        for tree in histories(n - 1):
            yield from leaf_splits(tree)


def reduce_law(law, index):
    out = Counter()
    for profile, weight in law.items():
        out[tuple(profile[i] for i in index)] += weight
    return out


def superuniform(histogram):
    total = sum(histogram.values())
    for threshold in histogram:
        assert sum(w for p, w in histogram.items() if p <= threshold) <= threshold * total


def main():
    finite_ranks = 0
    finite_profiles = 0
    shape_histories = 0
    redundant_profiles = 0
    tail_values = 0
    for n in range(2, 12):
        features = daughters(n)
        w = exact_law(n, features)
        assert sum(w.values()) == factorial(n - 1)
        if n <= 9:
            brute = Counter(tree_profile(tree, features)[1] for tree in histories(n))
            assert brute == w
            shape_histories += sum(brute.values())
            assert moments_from_splits(n, features) == moments_from_law(w)
        finite_profiles += len(w)
        score = Mahalanobis(*moments_from_law(w))
        assert score.rank == len(features) - (n - 1)
        assert sum(weight * score.squared(x) for x, weight in w.items()) == score.rank * factorial(n-1)
        for k in range(2, n + 1):
            truncated = daughters(k)
            law = reduce_law(w, range(len(truncated)))
            if n <= 9:
                assert law == exact_law(n, truncated)
            phi = Mahalanobis(*moments_from_law(law))
            cardinal = len(truncated)
            if n == k:
                assert phi.rank == cardinal - (n - 1)
            elif n == k + 1:
                assert phi.rank == cardinal - k // 2
            else:
                assert phi.rank == cardinal
            finite_ranks += 1
            if k > 5:
                continue
            merged = Counter()
            for profile, weight in law.items():
                added = tuple(sum(x for x, (i, j) in zip(profile, truncated) if i+j == size)
                              for size in clades(k))
                merged[profile + added + (profile[0],)] = weight
            extended = Mahalanobis(*moments_from_law(merged))
            assert extended.rank == phi.rank
            for x in merged:
                assert extended.squared(x) == phi.squared(x[:cardinal])
                redundant_profiles += 1
            p_hist = Counter()
            for x, weight in law.items():
                strict, atom = exact_tail(x, law, phi)
                p_hist[strict + atom] += weight
            superuniform(p_hist)
            tail_values += len(p_hist)

        as_clades = Counter()
        for profile, weight in w.items():
            count = tuple(sum(x for x, (i, j) in zip(profile, features) if i+j == size)
                          for size in clades(n))
            as_clades[count] += weight
        assert as_clades == exact_law(n, clades(n))
        assert Mahalanobis(*moments_from_law(as_clades)).rank == max(n - 3, 0)
        finite_ranks += 1

    feature = (2,)
    w = exact_law(4, feature)
    balanced = (2,)
    phi = Mahalanobis(*moments_from_law(w))
    assert phi.squared(balanced) == 2
    assert exact_tail(balanced, w, phi) == (0, Fraction(1, 3))
    assert phi.squared((1,)) == Fraction(1, 2)
    sampled_hist = Counter()
    for samples in product(w, repeat=4):
        observed, *draws = samples
        upper = sum(phi.squared(x) >= phi.squared(observed) for x in draws)
        sampled_hist[Fraction(1 + upper, 4)] += prod(w[x] for x in samples)
    superuniform(sampled_hist)
    print(json.dumps({
        "uniform_forward_histories": shape_histories,
        "full_daughter_profile_atoms": finite_profiles,
        "sharp_finite_covariance_rank_cases": finite_ranks,
        "profiles_with_redundant_coordinates": redundant_profiles,
        "calibrated_nonrandomized_p_values": tail_values,
        "rank_calibration_draw_sequences": sum(sampled_hist.values()),
        "four_leaf_balanced_exact_p": "1/3",
    }, indent=2))


if __name__ == "__main__":
    main()
