"""Independent small-law and inversion checks. Run with Python assertions enabled."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, exp, inf, isclose, log, prod, sqrt
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from intervals import circular_coordinates, confidence_network, contrasts, grouped_intervals
from sites import SiteInterval, circular_sites, count_band, mean_network, single_change_sites


def expect_error(call):
    try:
        call()
    except ValueError:
        return
    raise AssertionError("invalid input accepted")


def grouped():
    rng = Random(61109)
    for n in range(2, 23):
        rows = [[rng.uniform(-2, 5) for _ in range(4)] for _ in range(n)]
        weights = [rng.uniform(0.25, 3) for _ in rows]
        mean, total, z = contrasts(rows, weights)
        for j in range(4):
            assert isclose(mean[j], sum(row[j] * w for row, w in zip(rows, weights)) / total)
        for r in range(1, n):
            blocks = n // (r + 1)
            values = [[0] * 4] + z
            groups = [values[k * (r + 1):(k + 1) * (r + 1)] for k in range(blocks)]
            scales = [[sqrt(sum(v[j] ** 2 for v in g[1:])) for j in range(4)] for g in groups]
            scores = sorted(max(abs(a) / b for a, b in zip(g[0], d))
                            for g, d in zip(groups[1:], scales[1:]))
            for alpha in (F(1, 25), F(1, 3), F(19, 20)):
                intervals, k, q = grouped_intervals(rows, r=r, precisions=weights, rng=rng, alpha=alpha)
                assert abs(F(k) - blocks * (1 - alpha)) < 1
                assert isclose(q, inf if k == blocks else scores[k - 1] if k else 0)
                for j, (lo, hi) in enumerate(intervals):
                    radius = q * scales[0][j] / sqrt(total)
                    assert isclose(lo, max(0, mean[j] - radius))
                    assert isclose(hi, mean[j] + radius)
    intervals, k, q = grouped_intervals([[7, -1]] * 6, r=2, alpha=F(1, 2))
    assert k == 1 and q == 0 and intervals == [(0, inf)] * 2
    expect_error(lambda: grouped_intervals([[1], [2]], r=2))
    expect_error(lambda: grouped_intervals([[1], [2]], precisions=[0, 1]))
    expect_error(lambda: list(circular_coordinates([[0, 1, 0], [1, 0, 0], [1, 0, 0]])))


def singular():
    rng = Random(95248)
    target = [0, 0.8, 1.3, 0]
    scales = [0.2, 1.1, 3.7, 8.0]
    weights = [0.5 + j / 10 for j in range(25)]
    count, rep = [0] * 5, 4800
    for _ in range(rep):
        rows = []
        for w in weights:
            a, b = rng.gauss(0, 1), rng.gauss(0, 1)
            noise = [a, -a, b, (3*a + 4*b) / 5]
            rows.append([t + s * e / sqrt(w) for t, s, e in zip(target, scales, noise)])
        box, _, _ = grouped_intervals(rows, r=2, precisions=weights, alpha=F(1, 5), rng=rng)
        hit = [l <= t <= h for (l, h), t in zip(box, target)]
        for j, covered in enumerate(hit + [all(hit)]):
            count[j] += covered
    assert abs(count[-1] / rep - 0.8) < 0.025
    assert (max(count[:-1]) - min(count[:-1])) / rep < 0.025
    print("Grouped Gaussian illustration", [round(c / rep, 4) for c in count])


def tie(n, k, lo, hi):
    left = F(sum(comb(n, b) for b in range(k)), 2 ** n)
    width = F(comb(n, k), 2 ** n)
    return max(0, min(hi, left + width) - max(lo, left)) / width


def chance(probs, lo, hi):
    n = len(probs)
    return sum(prod(p if b else 1-p for b, p in zip(bits, probs)) * tie(n, sum(bits), lo, hi)
               for bits in product([False, True], repeat=n))


def exact_sites():
    lo, hi = F(1, 10), F(9, 10)
    alphabet = [F(-1), F(0), F(1)]
    masses = [F(1, 8), F(1, 4), F(5, 8)]
    mean = sum(a * p for a, p in zip(alphabet, masses))
    marginals = []
    for n in (0, 1, 3, 5):
        rate = F(0)
        for word in product(range(3), repeat=n):
            fair = [(2 + mean - alphabet[a])/4 for a in word]
            rate += prod(masses[a] for a in word) * chance(fair, lo, hi)
        assert rate == hi - lo
        marginals.append(rate)
    assert prod(marginals) == (hi - lo) ** len(marginals)
    for n in (0, 1, 7, 19, 64, 130):
        for q in (F(0), F(1, 5), F(49, 100)):
            actual = sum(comb(n, k) * q ** k * (1 - q) ** (n - k) * tie(n, k, lo, hi)
                         for k in range(n + 1))
            bound = (sqrt(q / 2) + sqrt((1 - q) / 2)) ** n / sqrt(lo)
            assert float(actual) <= bound + 1e-15


class Fixed:
    def __init__(self, val):
        self.value = val
        self.bits = 100

    def bounds(self, _):
        return self.value, self.value


def decisions():
    for n in range(9):
        for dimension in (1, 2, 7):
            for u in (F(0), F(1, 3), F(3, 4), F(1)):
                for width in (F(1, 2), F(4, 5), F(1, 9)):
                    a, b = count_band(n, dimension, width ** dimension, Fixed(u))
                    valid = []
                    for k in range(n + 1):
                        z = F(sum(comb(n, i) for i in range(k)) + u * comb(n, k), 2**n)
                        if (1-width)/2 < z <= (1+width)/2:
                            valid.append(k)
                    assert valid == list(range(a, b + 1))
    rng = Random(745)
    for n in range(25):
        trials = [(F(0), F(1)), (F(1, 4), F(1, 2)), (F(2, 3), F(0))]
        obj = SiteInterval([rng.choice(trials) for _ in range(n)], 3, F(3, 5), rng)
        inner, outer = obj.enclosure(20)
        for i in range(51):
            x = F(i, 50)
            assert inner.contains(x) <= obj.contains(x) <= outer.contains(x)
            assert obj.contains(x) == obj.contains(x)
    expect_error(lambda: mean_network({"a": [F(-1)]}))
    expect_error(lambda: mean_network({"a": [0]}, alpha=1))


def distances():
    weights = {(0, 1): F(1, 10), (1, 3): F(1, 5), (2, 4): F(3, 10)}
    distance = [[sum(v for (i, j), v in weights.items() if (i <= a < j) != (i <= b < j))
                 for a in range(5)] for b in range(5)]
    coeff = dict(circular_coordinates(distance))
    assert all(v == weights.get(k, 0) for k, v in coeff.items())
    for i, j in combinations(range(5), 2):
        y = lambda a, b: exp(-float(distance[a][b]))
        a, b = y(i, j) * y(i - 1, j - 1), y(i, j - 1) * y(i - 1, j)
        assert isclose(log(b / a) / 2, float(coeff[i, j]), abs_tol=1e-14)
        assert isclose((1 + a - b * exp(-2 * float(coeff[i, j]))) / 2, 0.5)
    by_split, _, _ = confidence_network([distance] * 6, r=2, alpha=F(1, 2))
    assert all(box == (0, inf) for box in by_split.values())
    columns = list(product("AC", repeat=5)) * 7
    for mode in (False, True):
        result = circular_sites(columns, logarithmic=mode, rng=Random(794))
        assert result.keys() == coeff.keys()
        assert sum(len(box.trials) for box in result.values()) == len(columns) // (1 + mode)
        for (i, j), box in result.items():
            inner, outer = box.enclosure()
            for x in (F(0), F(1, 5), F(1)):
                assert inner.contains(x) <= box.contains(x) <= outer.contains(x)
            assert not mode or not box.contains(1)


def single_change():
    keys = [x for n in range(1, 5) for x in combinations(range(1, 5), n)]
    columns = ["".join("B" if j in key else "A" for j in range(5)) for key in keys]
    columns += ["AAAAA"] * len(keys)
    intervals = single_change_sites(columns, rng=Random(314))
    assert set(intervals) == set(keys)
    for interval in intervals.values():
        assert [(a, b) for a, b, _ in interval.trials] == [(0, F(1, 2)), (F(1, 2), F(1, 2))]
    sparse = single_change_sites(["BAAAB"], rng=Random(719))
    assert sparse.keys() == intervals.keys()
    assert sum(len(x.trials) for x in sparse.values()) == 1
    expect_error(lambda: single_change_sites(["BAC"]))
    expect_error(lambda: single_change_sites(["BAA", "AB"]))
    expect_error(lambda: single_change_sites([[1, None, 2]]))


if __name__ == "__main__":
    grouped()
    singular()
    exact_sites()
    decisions()
    distances()
    single_change()
    print("Grouped calibration, discrete coverage, power and distance checks passed.")
