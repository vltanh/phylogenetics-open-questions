#!/usr/bin/env python3
"""Independent exact count/word checks and the low-scale identity certificates."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial
import json
import random
from pathlib import Path

from exact_bootstrap import responses, low_scale_moments, compatible_counts


def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for a in range(n + 1):
            for tail in compositions(n-a, k-1):
                yield (a,) + tail


def direct_counts(probabilities, m, tie="uniform"):
    result = F(0)
    for counts in compositions(m, len(probabilities)):
        if counts[0] < max(counts):
            continue
        leaders = sum(c == counts[0] for c in counts)
        if tie == "strict" and leaders > 1:
            continue
        weight = F(factorial(m), leaders if tie == "uniform" else 1)
        for x, c in zip(probabilities, counts):
            weight *= x**c / factorial(c)
        result += weight
    return result


def direct_words(probabilities, m):
    result = F(0)
    for word in product(range(len(probabilities)), repeat=m):
        counts = Counter(word)
        if counts[0] != max(counts.values()):
            continue
        leaders = sum(counts[i] == counts[0] for i in range(len(probabilities)))
        weight = F(1, leaders)
        for i in word:
            weight *= probabilities[i]
        result += weight
    return result


def main():
    rng = random.Random(1995)
    summary = Counter()
    for k in range(1, 7):
        for _ in range(12):
            w = [rng.randrange(0, 8) for _ in range(k)]
            if not sum(w):
                w[0] = 1
            p = tuple(F(x, sum(w)) for x in w)
            laws = {}
            for tie in ("strict", "uniform", "weak"):
                laws[tie], _ = responses(p, 7, tie)
                for m in range(1, 8):
                    assert laws[tie][m-1] == direct_counts(p, m, tie), (p, m, tie)
                    summary["count_vector_comparisons"] += 1
            for strict, uniform, weak in zip(laws["strict"], laws["uniform"], laws["weak"]):
                assert 0 <= strict <= uniform <= weak <= 1
                summary["tie_sandwich_checks"] += 1
            moments = low_scale_moments(p)
            for m in range(1, 5):
                assert laws["uniform"][m-1] == moments[f"B{m}"]
                summary["low_scale_moment_checks"] += 1
            if k <= 4:
                for m in range(1, 6):
                    assert laws["uniform"][m-1] == direct_words(p, m)
                    summary["ordered_word_comparisons"] += 1
            padded, _ = responses(p + (F(0),), 7)
            assert padded == laws["uniform"]
            summary["zero_padding_checks"] += 1
    # Any number of equal positive rivals: the exact inverse recovers that number.
    for k in range(1, 31):
        for p in (F(1, 5), F(1, 3), F(1, 2), F(7, 8)):
            b, _ = responses((p,) + ((1-p)/k,) * k, 4)
            inferred = p * (1-p)**2 / (p*(1+p-p*p) - b[2])
            assert inferred == k
            summary["equal_rival_inverse_checks"] += 1
    a = (F(1,2), F(1,12), F(5,24), F(5,24))
    b = (F(1,2), F(1,4), F(1,8), F(1,8))
    aa, _ = responses(a, 8)
    bb, _ = responses(b, 8)
    assert aa[:3] == bb[:3] == [F(1,2), F(1,2), F(37,64)]
    assert bb[3] - aa[3] == F(1,1152)
    summary["positive_collision_certificates"] = 1
    assert all(x > 0 for x in a+b)
    # Compare sorted partitions with a labeled composition oracle, including padded zeros.
    for n in range(1, 13):
        for a in range(1, n + 1):
            for r in range(1, 6):
                expected = {tuple(sorted(filter(bool, v), reverse=True))
                            for v in compositions(n - a, r)}
                got = list(compatible_counts(n, a, {}, r))
                assert set(got) == expected and len(got) == len(expected)
                for v in got:
                    law = tuple(F(x, n) for x in (a, *v))
                    curve, _ = responses(law, r + 1)
                    data = {m: (x, x) for m, x in enumerate(curve, 1) if m != 2}
                    assert list(compatible_counts(n, a, data, r)) == [v]
                    summary["exact_grid_inversions"] += 1
    partial = {3: (aa[2], aa[2])}
    keep = set(compatible_counts(24, 12, partial, 3))
    assert keep == {(5, 5, 2), (6, 3, 3)}
    partial[4] = (aa[3], bb[3])
    assert set(compatible_counts(24, 12, partial, 3)) == keep
    partial[4] = (aa[3], aa[3])
    assert set(compatible_counts(24, 12, partial, 3)) == {(5, 5, 2)}
    assert not list(compatible_counts(39, 19, {1: ("0", "1/4")}, 4))
    assert not list(compatible_counts(8, 7, {}, 0))
    assert list(compatible_counts(8, 8, {5: (1, 1)}, 0)) == [()]
    # Polynomial size example, far beyond feasible word enumeration.
    big, work = responses((F(2,5),) + (F(1,50),)*30, 40)
    assert len(big) == 40 and all(0 <= x <= 1 for x in big)
    summary["forty_draw_evaluations"] = 40
    output = dict(summary)
    output["forty_draw_work"] = work
    output["collision_A_B4"] = str(aa[3])
    output["collision_B_B4"] = str(bb[3])
    print(json.dumps(output, indent=2))
    (Path(__file__).parent / "verification.json").write_text(json.dumps(output, indent=2)+"\n")


if __name__ == "__main__":
    main()
