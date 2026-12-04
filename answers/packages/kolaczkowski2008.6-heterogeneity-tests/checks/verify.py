"""Compare the certifier with independent explicit F81 state summation."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
from random import Random
import json

from certify import (box_likelihood, enclosure, parse_model, predictive_mass, run,
                     simplex_upper, upper_pattern)


def from_point(point):
    return {name: tuple((value, value) for value in values)
            for name, values in point.items()}


def direct(model, point, pattern, d):
    weight, components, _ = model

    def states(tree, parent):
        if isinstance(tree, int):
            return int(parent == pattern[tree])
        result = F(0)
        for child_states in product(range(d), repeat=len(tree)):
            weight = F(1)
            for (retention, composition, child), state in zip(tree, child_states, strict=True):
                a = point[retention][0]
                q = point[composition][state]
                weight *= (a * int(parent == state) + (1 - a) * q) * states(child, state)
            result += weight
        return result

    return sum(w * sum(q * states(tree, s) for s, q in enumerate(point[root]))
               for w, (root, tree) in zip(point[weight], components, strict=True))


def star_costs(a, p, leaves):
    return [{"retention": x, "composition": y, "child": leaf}
            for x, y, leaf in zip(a, p, leaves, strict=True)]


def stationary_binary(size, components):
    leaves = [str(i) for i in range(size)]
    unit = [["0", "1"]]
    bounds = {"w": unit * components, "q": unit * 2, "a": unit, "b": unit}
    atoms = [{"root": "q", "tree": star_costs(
        [(("a", "b")[(i + m) % 2]) for i in range(size)], ["q"] * size, leaves)}
        for m in range(components)]
    return parse_model({"weights": "w", "components": atoms, "bounds": bounds},
                       leaves, 2)


def check_simplex():
    width = [(F(1, 8), F(5, 8)), (F(0), F(3, 8)), (F(2, 8), F(7, 8))]
    for values in product(range(4), repeat=3):
        samples = [tuple(F(x, 8) for x in h) for h in product(range(9), repeat=3)]
        points = [h for h in samples if sum(h) == 1 and
                  all(lo <= v <= hi for v, (lo, hi) in zip(h, width, strict=True))]
        assert simplex_upper(width, values) == max(sum(a * b for a, b in zip(p, values))
                                                   for p in points)


def check_pruning():
    rng = Random(1874)
    leaves = ["a", "b", "c"]
    for d in (2, 3):
        simplex = [["0", "1"]] * d
        spec = {"weights": "w", "bounds": {"w": [["0", "1"]] * 2, "pi": simplex,
                "eta": simplex, "x": [["0", "1"]], "y": [["0", "1"]]},
                "components": [{"root": "pi", "tree": [
                    {"retention": "x", "composition": "pi", "child": [
                        {"retention": "x", "composition": "eta", "child": "a"},
                        {"retention": "y", "composition": "pi", "child": "b"}]},
                    {"retention": "y", "composition": "eta", "child": "c"}]},
                    {"root": "eta", "tree": star_costs(
                        ["x", "y", "x"], ["pi", "pi", "eta"], leaves)}]}
        model, box = parse_model(spec, leaves, d)
        for _ in range(12):
            point = {}
            for key, bounds in box.items():
                if key in model[2]:
                    data = [rng.randrange(0, 4) for _ in bounds]
                    total = sum(data)
                    values = [F(x, total) for x in data] if total else [F(1, len(bounds))] * len(bounds)
                else:
                    values = [F(rng.randrange(0, 5), 4)]
                point[key] = values
            delta = F(1, 16)
            narrow = {key: tuple((max(F(0), v - delta / 2), min(F(1), v + delta / 2))
                                 for v in values) for key, values in point.items()}
            total = F(0)
            for pattern in product(range(d), repeat=3):
                exact = direct(model, point, pattern, d)
                total += exact
                assert exact == upper_pattern(model, from_point(point), pattern, d)
                upper = upper_pattern(model, narrow, pattern, d)
                assert exact <= upper <= min(F(1), exact + (4 * (1 + F(d, 2)) + F(d, 2) + 1) * delta)
                assert upper <= upper_pattern(model, box, pattern, d) <= 1
            assert total == 1


def check_enclosure():
    spec = stationary_binary(2, 2)
    counts = Counter({(0, 1): 8, (1, 0): 8})
    lo, hi, _ = enclosure([spec], counts, 2, 120)
    exact = F(1, 4) ** 16
    assert lo <= exact <= hi
    lo2, hi2, _ = enclosure([spec], counts, 2, 360)
    assert lo <= lo2 <= exact <= hi2 <= hi
    candidates = [dict(a=[a], b=[b], w=[w, 1 - w], q=[q, 1 - q])
                  for a, b, w, q in product((F(0), F(1, 2), F(1)), repeat=4)]
    model, box = spec
    assert max(box_likelihood(model, from_point(point), counts, 2)
               for point in candidates) == exact
    lo3, hi3, _ = enclosure([spec, (model, from_point(candidates[0]))], counts, 2, 360)
    assert lo3 <= exact <= hi3


def check_simultaneous_crossing():
    families = [
        [{(0,): F(1, 2), (1,): F(1, 2)}, {(0,): F(0), (1,): F(1)}],
        [{(0,): F(1, 2), (1,): F(1, 2)}, {(0,): F(1), (1,): F(0)}],
    ]
    for true_zero in [F(0), F(1, 2), F(1)]:
        true_law = {(0,): true_zero, (1,): 1 - true_zero}
        true_families = [family for family in families if true_law in family]
        alpha = F(1, 4)
        error_mass = F(0)
        for samples in product(((0,), (1,)), repeat=9):
            weight = prod(true_law[x] for x in samples)
            if not weight:
                continue
            for length in range(1, 10):
                prefix = samples[:length]
                numerator, _ = predictive_mass(prefix, 2)
                if any(max(prod(p[x] for x in prefix) for p in family) < alpha * numerator
                       for family in true_families):
                    error_mass += weight
                    break
        assert error_mass <= alpha
    assert sum(predictive_mass(list(samples), 3)[0]
               for samples in product(((0,), (1,), (2,)), repeat=5)) == 1


def check_tetrad():
    leaves = ["a", "b", "c", "d"]
    point = dict(w=[F(1, 2)] * 2, q=[F(1, 2)] * 2, zero=[F(0)],
                 one=[F(1)], p=[F(1), F(0)])
    spec = {"weights": "w", "bounds": from_point(point), "components": [
        {"root": "q", "tree": star_costs(["one", "one", "zero", "zero"],
                                       ["q", "q", "q", "p"], leaves)},
        {"root": "q", "tree": star_costs(["zero", "zero", "one", "one"], ["q"] * 4, leaves)},
    ]}
    model, box = parse_model(spec, leaves, 2)
    mass = {x: upper_pattern(model, box, x, 2) for x in product((0, 1), repeat=4)}
    means = [sum(w * x[i] for x, w in mass.items()) for i in range(4)]

    def cov(i, j):
        return sum(w * x[i] * x[j] for x, w in mass.items()) - means[i] * means[j]

    assert means == [F(1, 2)] * 3 + [F(1, 4)]
    assert cov(0, 1) * cov(2, 3) - cov(0, 2) * cov(1, 3) == F(1, 64)
    spec["components"].reverse()
    swapped, new_box = parse_model(spec, leaves, 2)
    assert all(upper_pattern(swapped, new_box, x, 2) == w for x, w in mass.items())


if __name__ == "__main__":
    check_simplex()
    check_pruning()
    check_enclosure()
    check_simultaneous_crossing()
    check_tetrad()
    output = run(json.loads(Path(__file__).with_name("example.json").read_text()))
    assert output["nulls"]["homogeneous_composition"]["reject"]
    assert not output["nulls"]["free_composition"]["reject"]
    print("Pruning, simplex, global enclosures, finite-sequence crossing and tetrad checks passed.")
    print("The two-leaf example rejects tied composition and retains the unlinked null.")
