"""Synthetic wall-clock comparison for dense and sparse HGA trials."""

import json
from statistics import median
from time import perf_counter

from hga import Settings, next_generation, synthetic
from scoring import segment_dp


def compare_local(library, pool):
    segments = [c.alignment[15:75] for c in pool]
    small = frozenset((0, 2))
    expected = None
    timings = []
    for sparse in (False, True):
        samples = []
        for _ in range(3):
            start = perf_counter()
            result = tuple(segment_dp(a, small, library, sparse) for a in segments)
            samples.append(perf_counter() - start)
            if expected is None:
                expected = result
            assert result == expected
        timings.append(median(samples))
    return {"windows": len(segments), "width": 60, "dense_seconds": timings[0],
            "sparse_seconds": timings[1], "speedup": timings[0] / timings[1]}


def measure_generations(library, pool):
    expected = None
    measurements = []
    for sparse, workers, batch in ((False, 1, 1), (True, 1, 1), (True, 4, 8)):
        samples = []
        for _ in range(3):
            start = perf_counter()
            result = next_generation(library, Settings(407), pool, 0, workers, batch, 300, sparse)
            samples.append(perf_counter() - start)
            assert result.complete
            witness = result.population, result.admissions, result.attempted
            if expected is None:
                expected = witness
            assert witness == expected
        measurements.append({"sparse": sparse, "workers": workers, "batch": batch,
                             "median_seconds": median(samples), "attempted": result.attempted,
                             "evaluated": result.evaluated})
    return measurements


if __name__ == "__main__":
    library, pool = synthetic(427, 20, 150, 40)
    print(json.dumps({"rows": 20, "ungapped_width": 150, "population": len(pool), "repeats": 3,
                      "segment_dp": compare_local(library, pool),
                      "generation": measure_generations(library, pool)}, indent=2))
