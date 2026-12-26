#!/usr/bin/env python3
"""Independent exhaustive finite-law audit; no Lean compilation or simulation.

Enumerate every path of length at most six on two complement orbits. Check
the exact batch/stream identity, expectation one, and a first-crossing bound.
"""
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from spin_sparse import (COMPLEMENT, GROUPS, evidence, stream_evidence_exact,
                         summarize)


def main():
    assert {name: len(group) for name, group in GROUPS.items()} == {
        "JC": 24, "K80": 8, "K81": 4, "SSM": 2}
    assert all(COMPLEMENT in group for group in GROUPS.values())
    alphabet = ("AAA", "TTT", "ACC", "TGG")
    paths = 0
    rows = []
    for length in range(1, 7):
        total_evidence = Fraction(0)
        crossings = 0
        for path in product(alphabet, repeat=length):
            values = tuple(stream_evidence_exact(path, "SSM"))
            batch = evidence(summarize(path, "SSM"), exact=True)
            assert batch == values[-1]
            total_evidence += batch
            crossings += any(value >= 2 for value in values)
            paths += 1
        count = len(alphabet) ** length
        assert total_evidence == count
        crossing_probability = Fraction(crossings, count)
        assert crossing_probability <= Fraction(1, 2)
        rows.append({"length": length, "paths": count,
                     "expectation": "1",
                     "threshold_two_crossing_probability": str(crossing_probability)})
    assert paths == 5460
    assert rows[-1]["threshold_two_crossing_probability"] == "55/256"
    print(json.dumps({"status": "passed", "exhaustive_paths": paths,
                      "cases": rows}, indent=2))


if __name__ == "__main__":
    main()
