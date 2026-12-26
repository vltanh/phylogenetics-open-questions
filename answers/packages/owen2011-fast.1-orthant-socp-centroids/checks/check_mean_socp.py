#!/usr/bin/env python3
"""Independent checks for the centroid conic formulation and rational replay.

Reference distances enumerate all ordered proper supports, without conic
variables. Small global reference means minimize those distances on every
maximal compatible subset, independently of the vertex-cover enumeration.
The numerical comparisons supplement the paper; they are not formal proofs.
"""
from copy import deepcopy
from dataclasses import replace
from fractions import Fraction
from itertools import combinations, product
import json
import math
from pathlib import Path
import random

from mean_socp import (Data, compute, fixed_orthant, make_certificate,
                       minimum_cover, orthant_cover, prepare,
                       verify_upper_certificate)


def compatible(a, b, universe, mode):
    if mode == "rooted":
        return not a & b or a <= b or b <= a
    return any(not s for s in (a & b, a - b, b - a, universe - (a | b)))


def canonical(side, universe, mode):
    side = frozenset(side)
    return (min((side, universe - side), key=lambda s: (len(s), tuple(sorted(s))))
            if mode == "unrooted" else side)


def ordered_partitions(items, k):
    for labels in product(range(k), repeat=len(items)):
        if len(set(labels)) == k:
            yield [[a for a, label in zip(items, labels) if label == j] for j in range(k)]


def reference_squared(taxa, mode, left_rows, right_rows):
    universe = frozenset(taxa)
    left = {canonical(e["side"], universe, mode): float(Fraction(e["length"]))
            for e in left_rows if float(Fraction(e["length"])) > 1e-13}
    right = {canonical(e["side"], universe, mode): float(Fraction(e["length"]))
             for e in right_rows if float(Fraction(e["length"])) > 1e-13}
    shared = left.keys() & right.keys()
    free = shared | {a for a in left if all(compatible(a, b, universe, mode) for b in right)}
    free |= {b for b in right if all(compatible(a, b, universe, mode) for a in left)}
    baseline = sum((left.get(e, 0) - right.get(e, 0)) ** 2 for e in free)
    aa, bb = list(left.keys() - free), list(right.keys() - free)
    if not aa and not bb:
        return baseline
    best = math.inf
    for k in range(1, min(len(aa), len(bb)) + 1):
        for ap in ordered_partitions(aa, k):
            ar = [sum(left[a] ** 2 for a in g) for g in ap]
            for bp in ordered_partitions(bb, k):
                br = [sum(right[b] ** 2 for b in g) for g in bp]
                if any(ar[i] * br[i + 1] > ar[i + 1] * br[i] + 1e-11
                       for i in range(k - 1)):
                    continue
                if any(not compatible(a, b, universe, mode)
                       for i in range(k) for j in range(i) for a in ap[i] for b in bp[j]):
                    continue
                value = baseline + sum((math.sqrt(a) + math.sqrt(b)) ** 2
                                       for a, b in zip(ar, br))
                best = min(best, value)
    assert math.isfinite(best)
    return best


def random_tree(taxa, mode, rng):
    active = [frozenset([t]) for t in (taxa if mode == "rooted" else taxa[1:])]
    clusters = []
    while len(active) > 1:
        i, j = sorted(rng.sample(range(len(active)), 2), reverse=True)
        c = active.pop(i) | active.pop(j)
        active.append(c)
        if len(active) > 1:
            clusters.append(c)
    return [{"side": sorted(c), "length": str(rng.randint(1, 6))} for c in clusters]


def maximal_supports(data):
    n = len(data.axes)
    valid = []
    for code in range(1 << n):
        support = frozenset(i for i in range(n) if code & (1 << i))
        if not any(a in support and b in support for a, b in data.conflicts):
            valid.append(support)
    return sorted(tuple(sorted(s)) for s in valid if not any(s < t for t in valid))


def reference_mean(problem):
    from scipy.optimize import minimize
    data = prepare(problem)
    radius = max(sum(float(Fraction(e["length"])) for e in tree["edges"])
                 for tree in problem["sample"])
    best = math.inf
    for support in maximal_supports(data):
        def objective(values):
            candidate = [{"side": data.side(i), "length": x}
                         for i, x in zip(support, values)]
            return sum(float(Fraction(entry.get("weight", 1))) * reference_squared(
                data.taxa, data.mode, candidate, entry["edges"])
                for entry in problem["sample"])
        if not support:
            best = min(best, objective([]))
            continue
        result = minimize(objective, [radius / (2 * len(support))] * len(support),
                          method="Powell", bounds=[(0, radius)] * len(support),
                          options={"xtol": 1e-10, "ftol": 1e-11, "maxiter": 1000})
        # The origin is an exact boundary candidate which Powell can approach
        # without attaining. Include it explicitly.
        best = min(best, float(result.fun), objective([0] * len(support)))
    return best


def assert_close(actual, expected, tolerance=2e-6):
    assert abs(actual - expected) <= tolerance * max(1, abs(expected)), (actual, expected)


def reject(call):
    try:
        call()
    except (ValueError, TypeError, KeyError):
        return
    raise AssertionError("Malformed input/certificate was accepted")


def check_graph_cover():
    count = 0
    for n in range(6):
        possible = list(combinations(range(n), 2))
        for code in range(1 << len(possible)):
            edges = frozenset(e for i, e in enumerate(possible) if code & (1 << i))
            data = Data([], "rooted", tuple(range(n)), [], [], edges, None)
            cover = minimum_cover(edges, n)
            assert orthant_cover(data, cover) == maximal_supports(data)
            assert len(orthant_cover(data, cover)) <= 2 ** len(cover)
            for size in range(len(cover)):
                assert not any(all(a in s or b in s for a, b in edges)
                               for s in map(set, combinations(range(n), size)))
            count += 1
    reject(lambda: minimum_cover(frozenset({(0, 1), (2, 3)}), 1))
    return count


def check_fixed_distances(rng):
    count, largest_error = 0, 0.0
    for mode, sizes in [("rooted", [3, 4, 5]), ("unrooted", [4, 5, 6])]:
        for n in sizes:
            taxa = [str(i) for i in range(n)]
            for trial in range(10):
                left, right = random_tree(taxa, mode, rng), random_tree(taxa, mode, rng)
                problem = {"taxa": taxa, "mode": mode,
                           "sample": [{"edges": left}, {"edges": right}]}
                full = prepare(problem)
                source = dict(full.trees[0])
                if trial % 3 == 0 and source:
                    source[min(source)] = Fraction(0)
                data = replace(full, trees=[full.trees[1]], weights=[Fraction(1)])
                solution = fixed_orthant(data, tuple(sorted(source)), source)
                candidate = [{"side": data.side(i), "length": float(v)} for i, v in source.items()]
                expected = reference_squared(taxa, mode, candidate, right)
                assert_close(solution["value"], expected)
                certificate = make_certificate(data, solution)
                upper = verify_upper_certificate(data, certificate)
                rounded_candidate = [{"side": data.side(int(i)), "length": float(Fraction(v))}
                                     for i, v in certificate["lengths"].items()]
                rounded_value = reference_squared(taxa, mode, rounded_candidate, right)
                assert float(upper) + 2e-7 >= rounded_value
                largest_error = max(largest_error, abs(solution["value"] - expected))
                count += 1
    return count, largest_error


def check_product_means(rng):
    axes = [[list(s) for s in ["ab", "ac", "bc"]],
            [list(s) for s in ["de", "df", "ef"]]]
    count = 0
    for _ in range(12):
        m = rng.randint(2, 6)
        weights = [rng.randint(1, 3) for _ in range(m)]
        pages = [[rng.randrange(3) for _ in range(m)] for _ in range(2)]
        lengths = [[rng.randint(1, 6) for _ in range(m)] for _ in range(2)]
        problem = {"taxa": list("abcdef"), "mode": "rooted", "sample": [
            {"weight": str(weights[j]), "edges": [
                {"side": axes[h][pages[h][j]], "length": str(lengths[h][j])}
                for h in range(2)]} for j in range(m)]}
        expected, total = Fraction(0), sum(weights)
        for h in range(2):
            base = sum(Fraction(weights[j] * lengths[h][j] ** 2) for j in range(m))
            excess = max([0] + [sum(weights[j] * lengths[h][j] *
                                   (1 if pages[h][j] == p else -1) for j in range(m))
                                  for p in range(3)])
            expected += base - Fraction(excess ** 2, total)
        result = compute(problem)
        assert_close(result["numerical_objective_estimate"], float(expected))
        assert_close(float(verify_upper_certificate(prepare(problem), result["certificate"])),
                     float(expected))
        count += 1
    return count


def check_global_means(rng):
    count, error = 0, 0.0
    for mode, n in [("rooted", 4), ("unrooted", 5)]:
        taxa = [str(i) for i in range(n)]
        for _ in range(4):
            problem = {"taxa": taxa, "mode": mode, "sample": [
                {"weight": str(rng.randint(1, 3)), "edges": random_tree(taxa, mode, rng)}
                for j in range(3)]}
            result, reference = compute(problem), reference_mean(problem)
            assert_close(result["numerical_objective_estimate"], reference, 4e-6)
            upper = verify_upper_certificate(prepare(problem), result["certificate"])
            assert_close(float(upper), reference, 4e-6)
            error = max(error, abs(float(upper) - reference))
            count += 1
    return count, error


def check_edge_cases():
    example = json.loads((Path(__file__).with_name("example.json")).read_text())
    result = compute(example)
    data = prepare(example)
    assert result["orthants_solved"] == 6 and result["cover_size"] == 3
    assert_close(result["numerical_objective_estimate"], 76 / 3)
    cert = result["certificate"]
    bad = deepcopy(cert)
    bad["weighted_squared_upper"] = "0"
    reject(lambda: verify_upper_certificate(data, bad))
    bad = deepcopy(cert)
    for b in bad["sample_bounds"]:
        b["v"] = {i: "0" for i in b["v"]}
    reject(lambda: verify_upper_certificate(data, bad))
    bad = deepcopy(cert)
    bad["orthant"] = [0, 1]
    reject(lambda: verify_upper_certificate(data, bad))
    for mode in ["rooted", "unrooted"]:
        empty = {"taxa": list("abcd"), "mode": mode,
                 "sample": [{"edges": []}, {"weight": "3", "edges": []}]}
        assert compute(empty)["certificate"]["weighted_squared_upper"] == "0"
    same = {"taxa": list("abcd"), "sample": [
        {"weight": "1", "edges": [{"side": list("ab"), "length": "1"}]},
        {"weight": "2", "edges": [{"side": list("cd"), "length": "4"}]}]}
    r = compute(same)
    assert r["cover_size"] == 0 and r["orthants_solved"] == 1
    assert_close(r["numerical_objective_estimate"], 6)
    fractional = {"taxa": list("abc"), "mode": "rooted", "sample": [
        {"weight": "2/3", "edges": [{"side": list("ab"), "length": "3/2"}]},
        {"weight": "1/3", "edges": [{"side": list("ac"), "length": "1/2"}]}]}
    # On a tripod, the weighted signed excess is 5/6, and the minimum
    # squared objective is 19/12 - (5/6)^2 = 8/9.
    fractional_result = compute(fractional)
    assert_close(fractional_result["numerical_objective_estimate"], 8 / 9)
    assert_close(float(verify_upper_certificate(prepare(fractional),
                                               fractional_result["certificate"])), 8 / 9)
    assert_close(reference_mean(fractional), 8 / 9)
    malformed = deepcopy(example)
    malformed["sample"][0]["weight"] = "0"
    reject(lambda: prepare(malformed))
    malformed = deepcopy(example)
    malformed["cover"] = []
    reject(lambda: prepare(malformed))
    malformed = deepcopy(example)
    malformed["sample"][0]["edges"][0]["length"] = 1.5
    reject(lambda: prepare(malformed))


def main():
    rng = random.Random(201100001)
    graphs = check_graph_cover()
    print(f"PASS: all {graphs} graphs through five vertices, minimum covers and orthant completions")
    distances, distance_error = check_fixed_distances(rng)
    print(f"PASS: {distances} fixed-point SOCPs against exhaustive proper supports, including zero axes")
    products = check_product_means(rng)
    print(f"PASS: {products} arbitrary-sample product-of-tripod means against closed formulas")
    global_cases, mean_error = check_global_means(rng)
    print(f"PASS: {global_cases} global means against independent all-orthant geodesic minimization")
    check_edge_cases()
    print("PASS: rational upper-certificate replay, tamper rejection, empty and same-topology inputs")
    results = {"graph_cases": graphs, "fixed_distance_cases": distances,
               "product_mean_cases": products, "global_mean_cases": global_cases,
               "largest_distance_difference": distance_error,
               "largest_mean_difference": mean_error,
               "scope": "Numerical comparisons plus exact rational feasible-upper checks; no kernel verification or certified global optimum."}
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
