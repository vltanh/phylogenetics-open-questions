"""Cross-check forest sums, ascertainment, and the structured diffusion likelihood."""

from fractions import Fraction as F
from itertools import product
from math import exp, prod, sqrt
from pathlib import Path
from random import Random
from statistics import mean, variance
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from graph_pruning import Gate, Graph, estimate_site, sample_graph, validate


def brute(graph, observation):
    total = 0
    roots = tuple(graph.roots)
    for bits in product((0, 1), repeat=len(roots)):
        weight = prod(graph.roots[v] if b else 1 - graph.roots[v] for v, b in zip(roots, bits))
        states = dict(zip(roots, bits))
        for gate in sorted(graph.gates, key=lambda gate: gate.child, reverse=True):
            values = tuple(states[parent] for parent in gate.parents)
            states[gate.child] = (values[0] if gate.rule == "copy"
                                  else max(values) if gate.rule == "or" else min(values))
        if tuple(states[v] for v in graph.samples) == observation:
            total += weight
    return total


def generator_terms(i, j, parameters):
    drift, mutation, selection, migration = parameters
    for side, count in enumerate((i, j)):
        if not count:
            continue
        down = (i - 1, j) if side == 0 else (i, j - 1)
        up = (i + 1, j) if side == 0 else (i, j + 1)
        move = (i - 1, j + 1) if side == 0 else (i + 1, j - 1)
        coal = drift[side] * count * (count - 1) / 2
        a, b = mutation[side]
        s = selection[side]
        rate = migration[side]
        yield down, coal + count * a
        yield (i, j), -coal - count * (a + b) + count * s - count * rate
        yield up, -count * s
        yield move, count * rate


def moment_reference(initial, duration, parameters, degree, steps):
    indices = [(i, d - i) for d in range(degree + 1) for i in range(d + 1)]
    offset = {index: k for k, index in enumerate(indices)}
    operators = [
        [(offset[state], coefficient) for state, coefficient in generator_terms(i, j, parameters)
         if state in offset and coefficient]
        for i, j in indices
    ]
    values = [initial[0] ** i * initial[1] ** j for i, j in indices]

    def slope(vector):
        return [sum(c * vector[k] for k, c in row) for row in operators]

    def advance(vector, deltas, size):
        return [a + size * b for a, b in zip(vector, deltas)]

    step = duration / steps
    for _ in range(steps):
        a = slope(values)
        b = slope(advance(values, a, step / 2))
        c = slope(advance(values, b, step / 2))
        d = slope(advance(values, c, step))
        values = [v + step * (w + 2 * x + 2 * y + z) / 6 for v, w, x, y, z in zip(values, a, b, c, d)]
    return values[offset[(1, 1)]] - values[offset[(2, 1)]]


def assert_estimate(model, observation, expected, seed, number):
    rng = Random(seed)
    values = [estimate_site(model, observation, rng)[0] for _ in range(number)]
    observed = mean(values)
    mc_se = sqrt(variance(values) / len(values))
    assert abs(observed - expected) < 5 * mc_se + 1e-6, (observed, expected, mc_se)
    return {"graph_draws": len(values), "estimated": observed,
            "moment_or_closed_form": expected, "standard_error": mc_se}


def one_epoch(samples, frequency, duration, drift=0, selection=0):
    return validate({
        "samples": {"A": samples}, "root": {"A": frequency},
        "epochs": [{"duration": duration, "drift": {"A": drift}, "selection": {"A": selection}}],
    })


def main():
    hand = Graph(7, (0, 1, 2), {4: F(1, 4), 5: F(2, 3), 6: F(1, 2)},
                 (Gate(0, (3, 4), "or"), Gate(1, (3, 4), "and"), Gate(3, (5, 6), "or"),
                  Gate(2, (4,), "copy")))
    assert len(hand.detached()) == 2
    for pattern in product((0, 1), repeat=3):
        assert hand.probability(pattern) == brute(hand, pattern)
    assert sum(hand.probability(pattern) for pattern in product((0, 1), repeat=3)) == 1

    model = validate(json.loads((ROOT / "examples/two-demes.json").read_text())["model"])
    num_pruning = 8
    rng = Random(17)
    for _ in range(120):
        graph = sample_graph(model, rng)
        graph = Graph(graph.vertices, graph.samples, {vertex: F(p) for vertex, p in graph.roots.items()},
                      graph.gates)
        for pattern in product((0, 1), repeat=len(graph.samples)):
            assert graph.probability(pattern) == brute(graph, pattern)
            num_pruning += 1
        assert sum(graph.probability(pattern) for pattern in product((0, 1), repeat=len(graph.samples))) == 1

    sigmoid = lambda p, s, t: p * exp(s * t) / (1 - p + p * exp(s * t))
    estimates = {}
    for s in (-0.6, 0.6):
        p = sigmoid(0.35, s, 0.5)
        estimates[f"selection_{s}"] = assert_estimate(
            one_epoch(2, 0.35, 0.5, selection=s), (1, 0), p * (1 - p), 4305, 8000,
        )

    params = (tuple(model["epochs"][0]["drift"].values()), ((0.05, 0.13), (0.08, 0.02)),
              (0.2, -0.15), (0.31, 0.17))
    reference = moment_reference((0.31, 0.69), 0.24, params, 16, 250)
    refined = moment_reference((0.31, 0.69), 0.24, params, 18, 350)
    assert abs(reference - refined) < 1e-8
    estimates["joint_diffusion"] = assert_estimate(model, (1, 0, 1), refined, 7222, 12000)

    pulse = validate({
        "samples": {"A": 2, "B": 1}, "root": {"C": 0.2, "D": 0.8},
        "epochs": [{"duration": 0.0, "drift": {"A": 0, "B": 0},
                    "pulse": {"A": {"C": 0.25, "D": 0.75}, "B": {"D": 1}}}],
    })
    estimates["pulse"] = assert_estimate(pulse, (1, 0, 1), 0.65 * 0.35 * 0.8, 844, 8000)

    ascertainment = one_epoch(2, 0.3, 0.45, drift=0.7)
    retention = exp(-0.7 * 0.45) * 2 * 0.3 * 0.7
    rng = Random(537)
    kept = [estimate_site(ascertainment, (1, 0), rng, polymorphic=True, max_attempts=None)
            for _ in range(6000)]
    assert all(abs(value - 0.5) < 1e-15 for value, _ in kept)
    try:
        estimate_site(one_epoch(2, 0, 0), (1, 0), rng, polymorphic=True, max_attempts=4)
    except RuntimeError:
        failure_reported = True
    else:
        raise AssertionError("A capped impossible ascertainment run must fail explicitly")
    attempt_mean = mean(a for _, a in kept)
    assert abs(attempt_mean - 1 / retention) < 0.12
    print(json.dumps({"exact_graph_pruning_comparisons": num_pruning, "likelihood_checks": estimates,
                      "ascertainment": {"graphs": len(kept), "weight": kept[0][0],
                                        "capped_failure_reported": failure_reported,
                                        "sample_mean_attempts": attempt_mean,
                                        "exact_mean_attempts": 1 / retention}}, indent=2, sort_keys=True))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    main()
