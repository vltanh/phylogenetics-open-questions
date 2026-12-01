"""Median wall time and algorithmic work on a chain of symmetric level-two blobs."""
from statistics import median
from time import perf_counter
import argparse
import platform

import networkx as nx
from automorphisms import count_automorphisms
from verify import chain, orbit_stabilizer_mu


def timed(fn, repetitions):
    samples = []
    for _ in range(repetitions):
        start = perf_counter()
        result = fn()
        samples.append((perf_counter() - start) * 1000)
    return median(samples), result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repetitions", type=int, default=3)
    parser.add_argument("blobs", type=int, nargs="*", default=[1, 2, 4, 8, 12, 16])
    args = parser.parse_args()
    print(f"Python {platform.python_version()}, NetworkX {nx.__version__}, median of {args.repetitions}")
    print("b  vertices  local_orders  GI_calls  blob_ms  algorithm3_ms")
    for b in args.blobs:
        graph, labels = chain(b)
        t1, (count, stats) = timed(lambda: count_automorphisms(graph, labels), args.repetitions)
        t2, (baseline, calls) = timed(lambda: orbit_stabilizer_mu(graph, labels), args.repetitions)
        assert count == baseline == 2**b
        print(f"{b:2} {len(graph):8} {sum(s.orders_tested for s in stats):12} {calls:9}"
              f" {t1:8.2f} {t2:14.2f}", flush=True)


if __name__ == "__main__":
    main()
