"""Time the pair solver on highly symmetric, unbounded-level comparisons."""

from pathlib import Path
from random import Random
from statistics import median
from time import perf_counter_ns
import gc
import json
import platform
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from blob_iso import Network, count_isomorphisms, decompose, freeze
from checks.networks import exchange_layers
from checks.verify import relabel
from pair_count import pair_count


def main():
    seed = 260812430
    rng = Random(seed)
    results = []
    for m in (50, 250, 500, 5000):
        graph = exchange_layers(m)
        left, right = Network(graph), Network(relabel(graph, rng))
        core = freeze(*max(decompose(left)[1], key=lambda p: len(p[0])))
        trace = []
        assert pair_count(core, core, trace=trace) == 2 ** m
        assert trace == [(0, 0, 0)]
        item = {"rank": 2 * m, "exponent": m}
        for decision in (True, False):
            elapsed = []
            for _ in range(3):
                gc.collect()
                start = perf_counter_ns()
                factors = count_isomorphisms(left, right, "pairs", decision=decision)
                elapsed.append((perf_counter_ns() - start) / 1e6)
                assert factors == [1 if decision else 2 ** m]
            item["decision" if decision else "count"] = {
                "median_ms": round(median(elapsed), 3),
                "observations_ms": [round(t, 3) for t in elapsed]}
        results.append(item)
    print(json.dumps({"python": platform.python_version(), "seed": seed, "layers": results}, indent=2))


if __name__ == "__main__":
    main()
