"""Measure complete comparisons on fixed synthetic fixtures, including bridge detection."""

from argparse import ArgumentParser
from pathlib import Path
from random import Random
from statistics import median
from time import perf_counter_ns
import gc
import json
import platform
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from blob_iso import Network, count_isomorphisms, decompose, exact_product
from checks.networks import exchange_layers, random_network
from checks.verify import relabel
import igraph

SEED = 260812430


def negative(data):
    """Swap labels distinguished by a bounded local colour refinement in one blob."""
    net = Network(data)
    _, blobs = decompose(net)
    giant = max(blobs, key=lambda b: len(b[0]))[0]
    leaves = {k: v for k, v in data["leaves"].items() if net.incident[v][0][1] in giant}
    v = next(iter(leaves))
    colours = {x: 0 for x in net.incident}
    for depth in range(1, 17):
        keys = {}
        signatures = {
            x: tuple(sorted((s, colours[y]) for _, y, s in row))
            for x, row in net.incident.items()
        }
        colours = {x: keys.setdefault((colours[x], row), len(keys)) for x, row in signatures.items()}
        for w in leaves:
            if colours[leaves[v]] != colours[leaves[w]]:
                changed = dict(data["leaves"])
                changed[v], changed[w] = changed[w], changed[v]
                return {"leaves": changed, "edges": data["edges"]}, depth
    raise ValueError("No unequal profiles among leaves of the largest blob")


def measure(x, y, repeats, expected):
    times = {}
    for decision in (True, False):
        elapsed = []
        for _ in range(repeats):
            gc.collect()
            start = perf_counter_ns()
            factors = count_isomorphisms(x, y, "bliss", decision=decision)
            elapsed.append((perf_counter_ns() - start) / 1e6)
            assert bool(factors) == bool(expected)
            if not decision and expected != "positive":
                assert exact_product(factors) == expected
        mode = "decision" if decision else "count"
        times[mode] = {"median_ms": round(median(elapsed), 3),
                       "observations_ms": [round(t, 3) for t in elapsed]}
    return times


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--repeats", type=int, default=3)
    args = parser.parse_args()
    rng = Random(SEED)
    results = []
    for r in (100, 1000, 10000):
        data = random_network(100, r, rng, interleave=False)
        first = Network(data)
        tree, blobs = decompose(first)
        rank = max(sum(map(len, g.values())) // 2 + 1 - len(g) for g, _ in blobs)
        other, depth = negative(data)
        for case, fixture, expected in (("copy", data, "positive"), ("swap", other, 0)):
            second = Network(relabel(fixture, rng))
            assert decompose(second)[0] == tree
            row = {"case": case, "leaves": 100, "reticulations": r, "max_rank": rank}
            if case == "swap":
                row["separation_depth"] = depth
            row.update(measure(first, second, args.repeats, expected))
            results.append(row)
    for m in (50, 250, 500):
        data = exchange_layers(m)
        first = Network(data)
        second = Network(relabel(data, rng))
        row = {"case": "layers", "leaves": 2, "reticulations": 2 * m, "max_rank": 2 * m,
               "exponent": m}
        row.update(measure(first, second, args.repeats, 2**m))
        results.append(row)
    print(json.dumps({"python": platform.python_version(), "igraph": igraph.__version__,
                      "seed": SEED, "repeats": args.repeats, "comparisons": results}, indent=2))


if __name__ == "__main__":
    main()
