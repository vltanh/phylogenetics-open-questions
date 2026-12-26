"""Exact finite selective calibration and a Gaussian covariance/pivot replay."""

from fractions import Fraction as F
from itertools import combinations, product
from math import sqrt, prod
from functools import lru_cache
import re
import ast
from pathlib import Path
from random import Random
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from selective_quartets import (component_tail, split_stat, replacement_tail, guide_radius, likelihood_ratio,
                                analyze, categorical_counts, conditional_chi2, conditional_normal,
                                exact_multinomial, truncation, unconditional_pvalues, winner)


def five_taxon_trees():
    taxa = tuple(range(5))
    quartets = tuple(combinations(taxa, 4))
    cherries = tuple(combinations(taxa, 2))
    output = []
    for first, second in combinations(cherries, 2):
        if not set(first).isdisjoint(second):
            continue
        patterns = []
        for q in quartets:
            rows = set(q)
            pair = set(first) if set(first) <= rows else set(second)
            part = pair if q[0] in pair else rows - pair
            partner, = part - {q[0]}
            patterns.append(q.index(partner) - 1)
        output.append({"name": f"{first}|{second}", "splits": patterns})
    assert len(output) == 15
    return output


def finite_calibration():
    num = 0
    levels = (F(1, 20), F(1, 10), F(1, 4), F(1, 2))
    for n in range(13):
        by_guide = {g: [(xs, w, exact_multinomial(xs, g, True))
                        for xs, w in categorical_counts(n) if winner(xs) == g] for g in range(3)}
        for g, rows in by_guide.items():
            for common in (F(1, 3), F(2, 5), F(3, 5), F(9, 10), F(1)):
                p = [(1 - common) / 2] * 3
                p[g] = common
                observations = [(rows_p, w * p[0] ** xs[0] * p[1] ** xs[1] * p[2] ** xs[2])
                                for xs, w, rows_p in rows]
                for name in ("star", "t1", "equal_minors", "order"):
                    if name == "star" and common != F(1, 3):
                        continue
                    mass = sum(weight for _, weight in observations)
                    for level in levels:
                        rejected = sum(weight for tests, weight in observations if tests[name] <= level)
                        assert rejected <= level * mass, (n, g, common, name, level)
                        num += 1
    return num


def witness():
    guides = five_taxon_trees()
    configurations = [guides[i]["splits"] for i in (2, 3, 8)]
    weights = [[sum(a == b for a, b in zip(g["splits"], row)) for row in configurations]
               for g in guides]
    defs = (ROOT / "lean/SelectiveQuartets/Defs.lean").read_text()
    matrix = re.search(r"def witnessCoefficients[^=]*=\s*(.*?)\n\ndef", defs, re.S)[1]
    assert ast.literal_eval(matrix.replace("!", "")) == weights
    masses = {"all": 0, "selected": 0}
    rejection = {name: [0, 0] for name in ("equality_5pct", "t1_10pct")}
    for xs, coefficient in categorical_counts(12):
        probability = coefficient * 4 ** xs[0]
        g = winner([sum(a * b for a, b in zip(w, xs)) for w in weights])
        selected = g == 1
        masses["all"] += probability
        masses["selected"] += probability * selected
        raw = unconditional_pvalues(xs, major=0)
        fails = (raw["equal_minors"] <= F(1, 20), raw["t1"] <= F(1, 10))
        for name, reject in zip(rejection, fails):
            if reject:
                rejection[name][0] += probability
                rejection[name][1] += probability * selected
    unconditional = {name: F(x, masses["all"]) for name, (x, _) in rejection.items()}
    conditional = {name: F(y, masses["selected"]) for name, (_, y) in rejection.items()}
    assert F(masses["selected"], masses["all"]) == F(19327, 1417176)
    assert unconditional["equality_5pct"] == F(4875503, 1088391168)
    assert unconditional["t1_10pct"] == F(50807, 11337408)
    assert conditional == {"equality_5pct": F(32, 251), "t1_10pct": F(32, 251)}
    case = {"target": 0, "guides": guides, "histories": [
        {"splits": configurations[0], "count": 6}, {"splits": configurations[2], "count": 6}]}
    expected_fixture = json.loads((ROOT / "examples/guide-selection.json").read_text())
    assert case == expected_fixture
    assert masses == {"all": 6**12, "selected": 29686272}
    assert rejection["equality_5pct"][1] == 3784704
    return {"selection_probability": str(F(masses["selected"], masses["all"])),
            "conditional": {k: str(v) for k, v in conditional.items()},
            "unconditional": {k: str(v) for k, v in unconditional.items()},
            "witness": analyze(case, replacement=True)}


def coalescent_edge():
    """Ordered gene-tree samples from a species tree with the cherry 04."""
    guides = five_taxon_trees()
    selected = [0] * 5
    rejected = [0] * 5
    agreements = [[sum(a == b for a, b in zip(g["splits"], row["splits"]))
                   for row in guides] for g in guides]
    labels = [g["splits"][0] for g in guides]
    paired = [int("(0, 4)" in g["name"]) for g in guides]
    assert [i for i, g in enumerate(guides) if "(0, 1)" in g["name"]] == [0, 1, 2]
    assert [i for i, x in enumerate(paired) if x] == [9, 10, 11]
    formal = (ROOT / "lean/SelectiveQuartets/EdgeDefs.lean").read_text()
    assert ast.literal_eval(re.search(r"def agreements[^=]*=\s*(.*?)\n\ndef", formal, re.S)[1]) == agreements
    assert ast.literal_eval(re.search(r"def topology[^=]*=\s*(\[.*?\])", formal)[1]) == labels
    tests = {xs: exact_multinomial(xs, 0)["star"] <= F(1, 20) for xs, _ in categorical_counts(4)}
    assert all(test == (4 in xs) for xs, test in tests.items())
    weights = [1 + 20*x for x in paired]
    assert [sum(w for w, j in zip(weights, labels) if j == k) for k in range(3)] == [25]*3
    total = unselected_rejections = 0
    for word in product(range(len(guides)), repeat=4):
        counts = tuple(sum(labels[i] == j for i in word) for j in range(3))
        mass = prod(weights[i] for i in word)
        total += mass
        unselected_rejections += mass * tests[counts]
        best = winner([sum(row[i] for i in word) for row in agreements])
        if "(0, 1)" in guides[best]["name"]:
            k = sum(paired[i] for i in word)
            selected[k] += 1
            rejected[k] += tests[counts]
    assert total == 75**4 and F(unselected_rejections, total) == F(1, 27)
    assert selected == [7011, 5880, 510, 0, 0]
    assert rejected == [243, 216, 54, 0, 0]
    retained, joint = (sum(c*21**k for k, c in enumerate(v)) for v in (selected, rejected))
    assert F(joint, retained) == F(1059, 13163) > F(1, 20)
    return {"selected": selected, "rejected": rejected, "selection_at_log5": str(F(retained, total)),
            "conditional_at_log5": str(F(joint, retained)), "unconditional_at_log5": str(F(1, 27))}


def rare_edge():
    guides = five_taxon_trees()
    configurations = [guides[i]["splits"] for i in (1, 10, 8)]
    assert [x[0] for x in configurations] == [0, 1, 2]
    assert "(2, 3)" in guides[11]["name"] and "(2, 3)" not in guides[8]["name"]
    scores = [[sum(a == b for a, b in zip(guides[i]["splits"], row)) for row in configurations]
              for i in (11, 8)]
    assert scores == [[1, 3, 0], [3, 1, 5]]
    output = {}
    for n in (12, 60):
        selected = rejected = 0
        for counts, weight in categorical_counts(n):
            best = winner([sum(u*v for u, v in zip(row, counts)) for row in scores])
            if best != 0:
                continue
            x, y, z = counts
            mass = weight * 3**x
            assert 7*(y-z) >= 3*n
            p = unconditional_pvalues(counts, 0)["equal_minors"]
            assert p <= F(49, 9*n)
            selected += mass
            rejected += mass * (p <= F(1, 20))
        conditional = F(rejected, selected)
        output[str(n)] = {"edge_mass": str(F(selected, 5**n)),
                          "conditional_equality_5pct": str(conditional)}
        if n == 12:
            assert conditional == F(486296, 661141)
            assert selected == 1322282
        else:
            assert conditional == 1
    return output


def component_calibration():
    guides = five_taxon_trees()
    splits = [g["splits"] for g in guides]
    groups = ((1, 2), (3,), (8,))
    alphabet = sum(groups, ())
    assert all(splits[g][0] == j for j, group in enumerate(groups) for g in group)
    scores = [[sum(a == b for a, b in zip(s, t)) for t in splits] for s in splits]

    @lru_cache(None)
    def get_guide(word):
        totals = [sum(scores[g][i] for g in word) for i in range(len(guides))]
        return winner(totals), tuple(totals)

    @lru_cache(None)
    def counts(word):
        return tuple(sum(g in group for g in word) for group in groups)

    def edge(word):
        return "(0, 1)" in guides[get_guide(word)[0]]["name"]

    n = 4
    retained = [x for x in product(alphabet, repeat=n) if edge(x)]
    selected_guides = set(get_guide(x)[0] for x in retained)
    assert len(selected_guides) > 1
    out = {}
    for star, likelihood in product((True, False), repeat=2):
        def statistic(word):
            score = likelihood_ratio if likelihood else split_stat
            return score(counts(word), star)

        def weight(i, g):
            # The minor totals vary by locus for T1. Each is one for the star.
            major = F(1) if star else F(i+2)
            left = F(i+1, n+2)
            return {1: major*left, 2: major*(1-left), 3: F(1), 8: F(1)}[g]

        pairs = []
        for x in retained:
            p = component_tail(x, groups, edge, statistic, star=star)
            w = prod(weight(i, g) for i, g in enumerate(x))
            pairs.append((p, w))
            g, totals = get_guide(x)
            h = guide_radius(guides, totals, g, n)
            assert p <= replacement_tail(counts(x), h, star=star, likelihood=likelihood)
        mass = sum(w for _, w in pairs)
        for level in set(p for p, _ in pairs):
            assert sum(w for p, w in pairs if p <= level) <= level * mass
        minimum = min(p for p, _ in pairs)
        assert 0 < minimum < 1
        key = ("star" if star else "t1") + ("_lr" if likelihood else "")
        out[key] = {
            "edge_probability": str(mass / prod(sum(weight(i, g) for g in alphabet)
                                                 for i in range(n))),
            "smallest_tail": str(minimum),
            "attainment_given_edge": str(sum(w for p, w in pairs if p == minimum) / mass),
        }
    return out


def replacement_checks():
    guides = five_taxon_trees()
    case = {"target": 0, "guides": guides, "histories": [{"count": 6, "splits": guides[2]["splits"]}]}
    homogeneous = analyze(case, replacement=True)["replacement_selective"]
    assert homogeneous == {"radius": 2, "star": "3/73", "t1": "1", "star_lr": "3/73", "t1_lr": "1"}
    # Full five-taxon alternatives in the Hamming ball.
    for a, b in product(guides, repeat=2):
        totals = [sum(4*(u == v) + (u == r) + (u == s) for u, v, r, s in
                      zip(g["splits"], guides[2]["splits"], a["splits"], b["splits"])) for g in guides]
        assert winner(totals) == 2
    missing = {"target": 0, "guides": guides + [guides[2]],
               "histories": case["histories"] + [{"count": 2, "splits": [None]*5}]}
    assert analyze(missing, replacement=True)["replacement_selective"] == homogeneous
    for n in range(5):
        for x, _ in categorical_counts(n):
            for h in range(n+1):
                for star, likelihood in product((False, True), repeat=2):
                    score = likelihood_ratio if likelihood else split_stat
                    worst = F(0)
                    for f in range(1 if star else x[0]+1):
                        origin = (0,)*(x[0]-f) + (1,)*x[1] + (2,)*x[2]
                        tail = mass = 0
                        for word in product(range(3), repeat=n-f):
                            counts = (word.count(0)+f, word.count(1), word.count(2))
                            tail += score(counts, star) >= score(x, star)
                            mass += sum(a != b for a, b in zip(word, origin)) <= h
                        worst = max(worst, F(tail, mass))
                    assert replacement_tail(x, h, star=star, likelihood=likelihood) == min(1, worst)
    return homogeneous


def gaussian_replay():
    rng = Random(18024)
    guide_weights = ((1, 0, 1), (-1, 1, 0), (0, -1, 2))
    shift = (0.7, -0.4, 0.0)
    direction = (0.2, 0.5, 0.3)
    norm = sqrt(sum(v * v for v in direction))
    direction = tuple(v / norm for v in direction)
    g = 0
    levels = (0.05, 0.2, 0.5, 0.8)
    retained = 0
    rejected = [[0] * len(levels) for _ in range(2)]
    for sample in range(30000):
        z = tuple(rng.gauss(0, 1) for _ in range(3))
        scores = [offset + sum(x * a for x, a in zip(z, w))
                  for offset, w in zip(shift, guide_weights)]
        if winner(scores) != g:
            continue
        retained += 1
        margins = [scores[g] - score for score in scores]
        changes = [tuple(a - b for a, b in zip(guide_weights[g], w)) for w in guide_weights]
        observed = sum(v * x for v, x in zip(direction, z))
        slopes = [sum(a * b for a, b in zip(delta, direction)) for delta in changes]
        scalar_bounds = truncation(margins, slopes, observed)
        scalar = conditional_normal(observed, scalar_bounds, True)
        for q in (observed - 0.3, observed + 0.3):
            shifted = [x + (q - observed) * sum(a * b for a, b in zip(w, direction))
                       for x, w in zip(scores, guide_weights)]
            assert (winner(shifted) == g) == (scalar_bounds[0] <= q <= scalar_bounds[1])
        r = sqrt(z[0] * z[0] + z[1] * z[1])
        slope = [(a * z[0] + b * z[1]) / r for a, b, _ in changes]
        radial_bounds = truncation(margins, slope, r, lower=0)
        radial = conditional_chi2(r, radial_bounds)
        for row, p in zip(rejected, (scalar, radial)):
            for i, level in enumerate(levels):
                row[i] += (p <= level)
    assert retained >= 9000
    for row in rejected:
        assert all(abs(x / retained - level) < 0.022 for x, level in zip(row, levels))
    assert 0.4 < conditional_normal(45.013, (45, 47), False) < 0.6
    return {"samples": 30000, "selected": retained, "levels": levels,
            "scalar_error": [x / retained for x in rejected[0]],
            "radial_error": [x / retained for x in rejected[1]]}


if __name__ == "__main__":
    print(json.dumps({"finite_checks": finite_calibration(), "bias": witness(), "rare_edge": rare_edge(),
                      "coalescent_edge": coalescent_edge(),
                      "components": component_calibration(), "replacement": replacement_checks(),
                      "gaussian": gaussian_replay()},
                     indent=2, sort_keys=True))
