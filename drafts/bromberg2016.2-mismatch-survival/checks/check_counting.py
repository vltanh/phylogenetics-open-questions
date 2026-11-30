#!/usr/bin/env python3
"""Exact independent checks of the credited masked-word counting engine."""
from itertools import product
import json
from pathlib import Path
import random
from time import perf_counter

from count_survival import count_survival
from mismatch_survival import brute_pair, count_collections


def brute_collections(left, right, maximum, budget):
    out = [0] * (maximum + 1)
    for x in left:
        for y in right:
            out = [a + b for a, b in zip(out, brute_pair(x, y, maximum, budget))]
    return out


def main():
    checks = 0
    strings = ["".join(word) for n in range(5) for word in product("AB", repeat=n)]
    for x in strings:
        for y in strings:
            for maximum in range(1, 5):
                for budget in range(3):
                    want = brute_pair(x, y, maximum, budget)
                    for engine in ("sort", "hash"):
                        got = count_survival([x], [y], maximum, budget, engine=engine)
                        assert got == want, (x, y, maximum, budget, engine, got, want)
                        checks += 1
    rng = random.Random(20261130)
    collection_checks = 0
    for _ in range(160):
        alphabet = rng.choice(["ACGT", "ACDEFGHIKLMNPQRSTVWY", "AΩ中🦋"])
        left = ["".join(rng.choices(alphabet, k=rng.randrange(0, 22)))
                for _ in range(rng.randrange(0, 5))]
        right = ["".join(rng.choices(alphabet, k=rng.randrange(0, 22)))
                 for _ in range(rng.randrange(0, 5))]
        maximum, budget = rng.randrange(1, 10), rng.randrange(0, 5)
        want = brute_collections(left, right, maximum, budget)
        for engine in ("sort", "hash"):
            got, stats = count_survival(left, right, maximum, budget, engine=engine, diagnostics=True)
            assert got == want, (left, right, maximum, budget, engine, got, want)
            assert stats["candidate_pairs_enumerated"] == 0
            collection_checks += 1
    # Long encoded keys explicitly exercise arbitrary-width exact arithmetic.
    for maximum in (33, 70):
        left = ["AΩ中🦋" * 20]
        right = ["AΩ中🦋" * 10 + "AΩA🦋" * 10]
        want = brute_collections(left, right, maximum, 1)
        for engine in ("sort", "hash"):
            assert count_survival(left, right, maximum, 1, engine=engine) == want
            collection_checks += 1
    # This is a timing illustration on one machine, not a biological experiment.
    benchmarks = []
    for n in (1000, 3000):
        left = ["".join(rng.choices("ACGT", k=n))]
        right = ["".join(rng.choices("ACGT", k=n))]
        entries = {}
        start = perf_counter()
        reference = count_collections(left, right, 9, 2)
        entries["diagonal_seconds"] = perf_counter() - start
        for engine in ("sort", "hash"):
            start = perf_counter()
            actual, stats = count_survival(left, right, 9, 2, engine=engine, diagnostics=True)
            entries[engine + "_seconds"] = perf_counter() - start
            assert actual == reference
            entries[engine + "_operations"] = stats
        benchmarks.append({"length_each": n, "maximum": 9, "budget": 2, **entries})
    result = {"result": "PASS", "exhaustive_binary_comparisons": checks,
              "collection_and_large_word_comparisons": collection_checks,
              "timings": benchmarks, "seed": 20261130,
              "scope": "exact implementation comparisons; not Lean compilation or phylogenetic evaluation"}
    Path(__file__).with_name("counting-verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
