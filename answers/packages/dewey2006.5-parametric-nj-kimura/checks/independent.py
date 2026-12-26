"""Enumerate raw alignments and compute quartets from opposite-pair products."""

from fractions import Fraction as F
from itertools import combinations

from parametric import aligned_factors, cells, exact_nj, summary_set


def literal_summaries(left, right):
    categories = {"AC": 1, "GT": 1, "AG": 2, "CT": 2, "AT": 3, "CG": 3}
    summaries = set()
    counts = [0] * 6

    def visit(i, j, previous):
        if i == len(left) and j == len(right):
            summaries.add(tuple(counts))
            return
        if i < len(left) and j < len(right):
            key = ''.join(sorted((left[i], right[j])))
            category = 0 if key[0] == key[1] else categories[key]
            counts[category] += 1
            visit(i + 1, j + 1, "M")
            counts[category] -= 1
        for orientation, ni, nj in (("X", i + 1, j), ("Y", i, j + 1)):
            if ni > len(left) or nj > len(right):
                continue
            opened = int(orientation != previous)
            counts[4] += 1
            counts[5] += opened
            visit(ni, nj, orientation)
            counts[4] -= 1
            counts[5] -= opened

    visit(0, 0, "M")
    return summaries


def quartet(supports, t, model):
    def primary(s):
        return 2 * s[0] - 3 * s[1] + (-2 + t) * s[2] - 3 * s[3] - 2 * s[4] - s[5]

    def factor(s):
        n = sum(s[:4])
        ts = s[2]
        tv = s[1] + s[3]
        if model == "JC":
            return F(3 * n, 3 * n - 4 * (ts + tv))
        if model == "K80":
            return F(n**3, (n - 2 * ts - tv)**2 * (n - 2 * tv))
        return F(n**3, (n - 2 * (s[1] + s[2])) * (n - 2 * (s[1] + s[3]))
                 * (n - 2 * (s[2] + s[3])))

    a, b, c, d, e, f = (factor(min(s, key=lambda row: (-primary(row), row))) for s in supports)
    return min(((a * f, 3), (b * e, 5), (c * d, 6)))[1]


def boundaries():
    rows = ("AGTTTCA", "ATTCTTA", "ATTTGTA", "ATTTTTA")
    supports = [literal_summaries(a, b) for a, b in combinations(rows, 2)]
    for (a, b), literal in zip(combinations(rows, 2), supports):
        assert literal == summary_set(a, b)
    scores = (F(-4), F(-5, 2), F(-1), F(0), F(1))
    expected = (5, 3, 5, 3, 5)
    assert tuple(quartet(supports, t, "K80") for t in scores) == expected
    shift = 1 << 55
    shifted = cells(4, (iter(s) for s in supports), (2, -3, -2 - shift, -3, -2, -1),
                    (0, 0, 1, 0, 0, 0), shift - 4, shift + 1, "K80")
    assert tuple(cell["splits"][0] for cell in shifted) == expected

    rows = ("TGACGTT", "TCACTGT", "TCGTGGT", "GCACGGT")
    second = [literal_summaries(a, b) for a, b in combinations(rows, 2)]
    assert tuple(quartet(second, F(-2), model) for model in ("JC", "K80", "K81")) == (5, 5, 6)


def correction_domains():
    equal = (16, 1, 1, 1, 0, 0)
    assert aligned_factors(equal, "K80") == aligned_factors(equal, "K81")
    assert aligned_factors(equal, "JC")**3 == aligned_factors(equal, "K81")
    for s, model in (((30, 5, 60, 5, 0, 0), "K80"), ((20, 60, 15, 5, 0, 0), "K81"),
                     ((0, 0, 0, 0, 10, 2), "JC")):
        try:
            aligned_factors(s, model)
        except ValueError:
            continue
        raise AssertionError("Accepted invalid logarithm or no aligned sites")
    try:
        exact_nj(3, [1, 0, 1])
    except ValueError:
        pass
    else:
        raise AssertionError("Accepted a zero log base")


if __name__ == "__main__":
    boundaries()
    correction_domains()
    print("Literal alignment counts and quartet products reproduce the boundary and model differences.")
    print("Corrected formulas agree on their shared special cases and reject undefined factors.")
