"""Check panel, diploid and history calculations by direct finite enumeration."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
import json
from math import prod
from pathlib import Path
import sys

CODE = Path(__file__).resolve().parents[1] / "code"
sys.path.insert(0, str(CODE))
from selection import counts, history, linked, summarize


def masks(n):
    return [format(i, f"0{n}b") for i in range(2**n)]


def bits(panel):
    x, y, z = (int(h, 2) for h in panel)
    return ((y & z & ~x).bit_count(), (x & z & ~y).bit_count())


def check_law(report, table):
    assert sum(table.values()) == 1
    assert {(r["ABBA"], r["BABA"]): r["probability"] for r in report["count_law"]} == {
        k: v for k, v in table.items() if v}
    mass = sum(prob for (a, b), prob in table.items() if a+b)
    assert mass == report["observation_probability"] == 1-report["undefined_probability"]
    if mass:
        scores = defaultdict(F)
        for (a, b), prob in table.items():
            if a+b and prob:
                scores[F(a-b, a+b)] += prob / mass
        assert scores == {r["score"]: r["probability"] for r in report["conditional_law"]}
        assert report["conditional_mean"] == sum(k*v for k, v in scores.items())
        a = sum(i*t for (i, j), t in table.items())
        b = sum(j*t for (i, j), t in table.items())
        assert report["ratio_of_expected_counts"] == (a-b)/(a+b)
    else:
        assert report["conditional_mean"] is None and report["ratio_of_expected_counts"] is None


def genotype_example():
    example = json.loads((CODE / "linked.json").read_text())
    words = example["haplotypes"]
    base = list(map(F, example["base"]))
    def score(h):
        a, b, c = map(int, h)
        return F(9*a + 9*b + 26*c - 24, 10)
    for e, rho in product((F(0), F(1, 10**8), F(1, 8), F(5, 24)-F(1, 10**6)),
                          (F(0), F(1, 34), F(1, 17), F(1, 2), F(1))):
        viability = [[1+e*(score(y)+score(t)) for t in words] for y in words]
        data = dict(example, viability=viability, mask_law=[1-rho, rho])
        result = linked(data)
        if e == F(1, 8) and rho == F(1, 34):
            assert result == linked(example)
        neutral = result["neutral"]
        selected = result["selected"]
        # Choose the survivor as an ordered diploid, then take a chromosome at random.
        table = defaultdict(F)
        for i, j, k in product(range(len(words)), repeat=3):
            prob = base[i]*base[j]*base[k]*viability[j][k]
            for t in (j, k):
                for z, p in zip(data["masks"], data["mask_law"], strict=True):
                    table[bits((words[i], words[t], z))] += prob*p/2
        check_law(selected, table)
        assert neutral["conditional_mean"] == neutral["ratio_of_expected_counts"] == 0
        assert [a-b for a, b in zip(selected["derived_frequencies"],
                                    neutral["derived_frequencies"], strict=True)] == [e/16, e/16, 3*e/8]
        assert selected["observation_probability"] == (9-e)/16
        assert selected["ratio_of_expected_counts"] == 2*e*(1+3*rho)/(12+6*rho+e*(1-3*rho))
        assert selected["conditional_mean"] == e*(17*rho-1)/(4*(9-e))


def short_panels():
    for n in (1, 2):
        words = masks(n)
        for w in product(range(3), repeat=len(words)):
            def below(i, j):
                return all(a <= b for a, b in zip(words[i], words[j], strict=True))
            if any(w[i] > w[j] and below(i, j) for i, j in product(range(len(w)), repeat=2)):
                continue
            for support in combinations_with_replacement(range(len(w)), 4):
                total = sum(w[i] for i in support)
                if not total or any(sum(len(support)*w[i]-total for i in support if words[i][j] == "1") < 0
                                    for j in range(n)):
                    continue
                for z in words:
                    value = F(0)
                    for i, j in product(support, repeat=2):
                        a, b = bits((words[i], words[j], z))
                        if a+b:
                            value += w[j]*F(a-b, a+b)
                    assert value >= 0


def couplings():
    transitions = set()
    for x, y, z, t in product(masks(3), repeat=4):
        if int(y, 2) & ~int(t, 2):
            continue
        before, after = bits((x, y, z)), bits((x, t, z))
        assert before == counts(x, y, z) and after == counts(x, t, z)
        transitions.add((before, after))
    for pair in product(transitions, repeat=2):
        p = [F(1, 3), F(2, 3)]
        left, right = [summarize(p, panel, 3) for panel in zip(*pair, strict=True)]
        if left["observation_probability"] and right["observation_probability"]:
            def tail(side, r):
                return sum(row["probability"] for row in side["conditional_law"] if row["score"] >= r)
            for side in (left, right):
                for row in side["conditional_law"]:
                    assert tail(left, row["score"]) <= tail(right, row["score"])


def sharp_bounds():
    for n in (1, 2, 3):
        counts = [(i, j) for i in range(n+1) for j in range(n+1-i)]
        for panel in combinations_with_replacement(counts, 3):
            p = [F(1, 3)]*3
            out = summarize(p, panel, n)
            z = out["observation_probability"]
            if not z:
                continue
            a, b = [sum(v, F(0))/3 for v in zip(*panel, strict=True)]
            lo, hi = out["sharp_mean_range_given_counts_and_Z"]
            assert -1 <= lo <= out["conditional_mean"] <= hi <= 1
            for t in (lo, (lo+hi)/2, hi):
                r = z*(t+1)/2
                s, u = ((a-r)/(n-1), (b-z+r)/(n-1)) if n > 1 else (F(0), F(0))
                weights = [1-z, r-s, s, z-r-u, u]
                assert min(weights) >= 0 and sum(weights) == 1
                assert r-s+n*s == a and z-r-u+n*u == b
                law = summarize(weights, [(0, 0), (1, 0), (n, 0), (0, 1), (0, n)], n)
                assert law["observation_probability"] == z and law["conditional_mean"] == t


def histories():
    data = json.loads((CODE / "history.json").read_text())
    n = len(data["panels"])
    rows = [tuple(map(F, row)) for stage in data["steps"] for row in stage["base"]]
    orders = [order for stage in data["steps"] for order in stage["order"]]
    w = [row for stage in data["steps"] for row in stage["fitness"]]
    def normalize(p, f):
        mass = [x*y for x, y in zip(p, f, strict=True)]
        return tuple(t/sum(mass) for t in mass) if sum(mass) else ()
    candidates = []
    for p, order in zip(rows, orders, strict=True):
        candidates.append({normalize(p, f) for f in product(range(2), repeat=n)
                           if all(f[i] <= f[j] for i, j in order)} - {()})
    def evaluate(policy):
        table = defaultdict(F)
        for tail in product(range(n), repeat=len(data["steps"])):
            path = (data["start"], *tail)
            prob = prod(policy[k*n+i][j] for k, (i, j) in enumerate(zip(path, tail)))
            table[bits(data["panels"][path[-1]])] += prob
        return table
    result = history(data, optimize=True)
    check_law(result["neutral"], evaluate(rows))
    check_law(result["selected"], evaluate([normalize(p, f) for p, f in zip(rows, w, strict=True)]))
    assert result["mean_response"] == result["selected"]["conditional_mean"] - result["neutral"]["conditional_mean"]
    values = []
    for policy in product(*candidates):
        table = evaluate(policy)
        z = sum(t for (a, b), t in table.items() if a+b)
        if z:
            values.append(sum(t*F(a-b, a+b) for (a, b), t in table.items() if a+b)/z)
    assert result["sharp_ordered_mean_range"] == [min(values), max(values)]
    assert min(values) <= result["selected"]["conditional_mean"] <= max(values)
    for start in range(n):
        fixed = history(dict(data, start=start, steps=[]), optimize=True)
        d = fixed["neutral"]["conditional_mean"]
        assert fixed["sharp_ordered_mean_range"] == (None if d is None else [d, d])
    vanish = dict(data, steps=[dict(base=[[F(1, 3)]*n]*n, fitness=[[0, 1, 0]]*n)])
    out = history(vanish, optimize=True)
    assert "mean_response" not in out and out["selected"]["observation_probability"] == 0
    assert out["sharp_ordered_mean_range"] == [-1, 1]


if __name__ == "__main__":
    genotype_example()
    short_panels()
    couplings()
    sharp_bounds()
    histories()
    print("Diploid, panel and history enumeration passed.")
