"""Time the complete solver on one wide and one narrow synthetic frontier."""

import argparse
import json
import os
from pathlib import Path
from statistics import median
import subprocess
from time import perf_counter


def measure(solver, problem, repeats):
    timings = []
    reference = None
    for workers in (1, 2, 4, 8):
        total_times, preparation_times, search_times = [], [], []
        for _ in range(repeats):
            start = perf_counter()
            run = subprocess.run([str(solver), str(workers)], input=problem,
                                 capture_output=True, text=True, check=True,
                                 env={**os.environ, "OMA_TIMING": "1"})
            total_times.append(perf_counter() - start)
            preparation, search = map(float, run.stderr.split())
            preparation_times.append(preparation)
            search_times.append(search)
            if reference is None:
                reference = run.stdout
            assert run.stdout == reference
        timings.append({
            "workers": workers,
            "total_seconds": round(median(total_times), 6),
            "prepare_seconds": round(median(preparation_times), 6),
            "search_seconds": round(median(search_times), 6),
        })
    return {"search": list(map(int, reference.splitlines()[-1].split())),
            "timing_medians": timings}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=Path)
    parser.add_argument("--repeats", type=int, default=7)
    args = parser.parse_args()
    weights = " ".join(["1"] * 10)
    tied = f"5 0 A\n0 0 0 0\n{'AAAAA ' * 5}\n{weights}\n"
    identical = " ".join(["A" * 180] * 5)
    diagonal = f"5 5 A\n0 2 2 0\n{identical}\n{weights}\n"
    print(json.dumps({
        "repeat_count": args.repeats,
        "wide": measure(args.solver.resolve(), tied, args.repeats),
        "narrow": measure(args.solver.resolve(), diagonal, args.repeats),
    }, indent=2))


if __name__ == "__main__":
    main()
