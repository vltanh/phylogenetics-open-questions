"""Exact checks of the cut, uniqueness, and exchangeability formulas."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
import json
from pathlib import Path
import random
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from star import (component_partition, extrema, half_slope, nonunique_at_star, star_test,
                  summarize, vector, within_pairs)
from candidate import distance, loss, test
from compute import find_mean, project


def subsets(values):
    for size in range(len(values) + 1):
        yield from map(frozenset, combinations(values, size))


def partitions(values):
    if not values:
        yield ()
        return
    for size in range(len(values)):
        for more in combinations(values[1:], size):
            block = (values[0], *more)
            for rest in partitions(tuple(x for x in values if x not in block)):
                yield block, *rest


def random_ultrametric(n, rng):
    clusters = [(i,) for i in range(n)]
    heights = sorted(rng.randrange(-6, 1) for _ in range(n - 2)) + [0]
    d = {}
    for height in heights:
        i, j = sorted(rng.sample(range(len(clusters)), 2), reverse=True)
        left, right = clusters.pop(i), clusters.pop(j)
        clusters.append((*left, *right))
        for a in left:
            for b in right:
                d[min(a, b), max(a, b)] = height
    return tuple(d[p] for p in combinations(range(n), 2))


def evaluate(sample, weights, direction, t):
    value = 0
    for x, w in zip(sample, weights, strict=True):
        delta = [t * u - v for u, v in zip(direction, x, strict=True)]
        value += w * (max(delta) - min(delta)) ** 2
    return value


def deterministic(n, sample, weights, stats):
    edges = tuple(combinations(range(n), 2))
    observations = [summarize(n, x, w) for x, w in zip(sample, weights, strict=True)]
    ambient_margin = min(half_slope(observations, w) for w in subsets(edges))
    options = [within_pairs(p) for p in partitions(tuple(range(n))) if 1 < len(p) < n]
    rooted_margin = min(half_slope(observations, w) for w in options)
    actual, proof, slope = star_test(n, observations)
    assert (ambient_margin == 0) == (rooted_margin >= 0) == actual
    stats["optimality_checks"] += 1
    if not actual:
        assert slope < 0 and 1 < len(proof) < n
        stats["descending_certificates"] += 1
    else:
        found = nonunique_at_star(n, observations)
        flat = {w for w in options if
                all(o.mass == 0 or (o.weighted_radius > 0 and
                                   bool(o.maximum & w) == (o.minimum <= w))
                    for o in observations)}
        assert bool(flat) == (found is not None)
        if found is not None:
            assert within_pairs(found) in flat
            stats["flat_certificates"] += 1
        stats["uniqueness_checks"] += 1

    zero = (0,) * len(edges)
    initial = evaluate(sample, weights, zero, Fraction(0))
    step = Fraction(1, 100)
    selected = options[:min(10, len(options))]
    for within in selected:
        direction = tuple(-int(p in within) for p in edges)
        on_ray = evaluate(sample, weights, direction, step)
        coefficients = [bool(o.maximum & within) - (o.minimum <= within)
                        for o in observations]
        predicted = (initial + 2 * step * half_slope(observations, within)
                     + step ** 2 * sum(w * c ** 2 for w, c in zip(weights, coefficients, strict=True)))
        assert predicted == on_ray
        stats["exact_quadratic_ray_checks"] += 1


def exchangeable_check(n, sample, rng, stats):
    edges = tuple(combinations(range(n), 2))
    d = dict(zip(edges, sample, strict=True))
    radius = max(sample) - min(sample)
    total = 0
    observations = []
    for perm in permutations(range(n)):
        transformed = (d[tuple(sorted((perm[i], perm[j])))] for i, j in edges)
        observations.append(summarize(n, transformed))
        total += radius

    proper = (list(subsets(edges))[1:-1] if n <= 4 else
              [frozenset(rng.sample(edges, rng.randint(1, len(edges) - 1)))
               for _ in range(40)])
    for within in proper:
        assert half_slope(observations, within) >= Fraction(total, len(edges))
        assert half_slope(observations, within_pairs(component_partition(n, within))) <= (
            half_slope(observations, within))
        stats["exchangeable_margin_checks"] += 1
    for blocks in partitions(tuple(range(n))):
        if 1 < len(blocks) < n:
            assert half_slope(observations, within_pairs(blocks)) >= Fraction(total, n)
            stats["rooted_exchangeability_checks"] += 1


def extremal(n, stats):
    pairs = tuple(combinations(range(n), 2))
    y = {e: 2 if 0 in e else int(e != (1, 2)) for e in pairs}
    orbit = [summarize(n, (y[tuple(sorted((p[i], p[j])))] for i, j in pairs))
             for p in permutations(range(n))]
    total = sum(o.weighted_radius for o in orbit)
    assert half_slope(orbit, frozenset(pairs) - {(1, 2)}) == Fraction(total, len(pairs))
    rooted = frozenset(e for e in pairs if 0 not in e)
    assert half_slope(orbit, rooted) == Fraction(total, n)
    stats["extremal_orbits"] += 1


def allocation(records, flows):
    net = Counter()
    for rec, row in zip(records, flows, strict=True):
        for key, mask, sign in (("low", rec.minimum, 1), ("high", rec.maximum, -1)):
            assert sum(Fraction(t) for a, b, t in row[key]) == rec.weighted_radius
            for a, b, t in row[key]:
                assert (a, b) in mask and Fraction(t) > 0
                net[a, b] += sign * Fraction(t)
    assert not any(net.values())


def rooted(n, sample, z, stats):
    """Compute all feasible cut slopes by direct rational perturbation."""
    result = test(n, sample, z, include_flow=True)
    records = [extrema({e: y[e] - z[e] for e in z}, w) for w, y in sample]
    levels = [set(z.values()), *({y[e] - z[e] for e in z} for _, y in sample)]
    step = min([Fraction(1)] + [a - b for row in levels for a in row for b in row if a > b]) / 4
    margins = []
    initial = loss(sample, z)
    stable = True
    flat = False
    for w in subsets(tuple(z)):
        if not w or len(w) == len(z):
            continue
        try:
            u = vector(n, [z[e] - step * int(e in w) for e in z])
        except ValueError:
            continue
        v = vector(n, [z[e] - 2 * step * int(e in w) for e in z])
        slope = half_slope(records, w)
        assert 4 * loss(sample, u) - loss(sample, v) - 3 * initial == 4 * step * slope
        margins.append(slope)
        if not slope:
            stable &= all(not half_slope([row], w) for row in records)
            flat |= initial == loss(sample, u)
        stats["rooted_feasible_cut_checks"] += 1
    assert result["is_mean"] == (min(margins) >= 0)
    if result["is_mean"]:
        allocation(records, result["allocation"])
        assert result["unique_rooted_mean"] == (not flat)
        assert result["strict_growth"] == (min(margins) > 0)
        assert result["iid_eventually_mean"] == stable
        assert result["iid_eventually_unique"] == (stable and not flat)
    for key in ("flat", "descent"):
        if key in result:
            out = result[key]
            u = vector(n, out["coordinates"])
            assert distance(z, u) == Fraction(out["step"]) > 0
            assert loss(sample, u) == Fraction(out["loss"])
            assert (loss(sample, u) < initial if key == "descent" else loss(sample, u) == initial)
    stats["rooted_candidate_checks"] += 1


def rooted_trials(rng, counts):
    for n in (3, 4):
        for _ in range(24):
            sample = [(Fraction(rng.randint(1, 5), rng.randint(1, 6)),
                       vector(n, random_ultrametric(n, rng))) for _ in range(rng.randint(1, 5))]
            point = {e: Fraction(rng.randint(-5, 5)) for e in sample[0][1]}
            z = vector(n, project(sample, point).values())
            assert all(distance(z, y) <= distance(point, y) for _, y in sample)
            sample.append((Fraction(0), vector(n, random_ultrametric(n, rng))))
            optimum = find_mean(n, sample)
            rooted(n, sample, optimum, counts)
            rooted(n, sample, z, counts)
            rooted(n, sample, sample[0][1], counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    counts = Counter()
    rng = random.Random(202602)
    folder = Path(__file__).resolve().parents[1] / "examples"
    for name in sorted(folder.glob("*.json")):
        spec = json.loads(name.read_text())
        if spec.get("space") == "palm":
            continue
        deterministic(spec["leaves"], [tuple(item["coordinates"]) for item in spec["observations"]],
                      [item.get("weight", 1) for item in spec["observations"]], counts)
    for n in range(3, 6):
        extremal(n, counts)
        for i in range(75):
            count = rng.randint(1, 9)
            sample = [random_ultrametric(n, rng) for _ in range(count)]
            weights = [Fraction(rng.randint(1, 6), rng.randint(1, 6)) for _ in sample]
            deterministic(n, sample, weights, counts)
        for _ in range(8):
            exchangeable_check(n, random_ultrametric(n, rng), rng, counts)
    rooted_trials(rng, counts)
    if args.check:
        assert dict(counts) == json.loads(Path(__file__).with_name("results.json").read_text())
    print(json.dumps(dict(counts), indent=2, sort_keys=True))
