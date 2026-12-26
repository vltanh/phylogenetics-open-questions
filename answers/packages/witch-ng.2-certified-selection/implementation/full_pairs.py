"""Recompute full-alignment pair counts from the generated output files."""
import argparse
from collections import Counter
import json
from math import comb, isclose
from pathlib import Path
from statistics import mean

from check import check
from evaluate import read
from report import PANELS, MODES


def pair_counts(folder, budget, minimum):
    backbone = read(folder / "backbone.fa")
    coordinates = json.loads((folder / "columns.json").read_text())
    prediction = read(folder / f"audit_{budget}_{minimum}/result.fa")
    assert set(prediction) == set(backbone) | set(coordinates)
    true, called, both = Counter(), Counter(), Counter()
    for name, sequence in prediction.items():
        if name in backbone:
            sites = [i for i, x in enumerate(backbone[name]) if x != "-"]
        else:
            sites = coordinates[name]
        positions = iter(sites)
        for i, x in enumerate(sequence):
            if x == "-":
                continue
            column = next(positions)
            if column is not None:
                true[column] += 1
            if x.isupper():
                called[i] += 1
                if column is not None:
                    both[column, i] += 1
        assert next(positions, "done") == "done"

    def count(histogram):
        return sum(comb(value, 2) for value in histogram.values())

    return count(true), count(called), count(both)


def verify(folder):
    rows = list(check(folder))
    index = 0
    for n, q, p, seeds in PANELS:
        for b, d in MODES:
            row = rows.pop(0)
            assert tuple(row[k] for k in ("n", "q", "noise", "b", "d")) == (n, q, p, b, d)
            rates = []
            for j in range(len(seeds)):
                actual, called, correct = pair_counts(folder / f"case{index + j}", b, d)
                rates.append((1 - correct / actual, 1 - correct / called))
            for key, values in zip(("spfn", "spfp"), zip(*rates)):
                assert isclose(row[key], mean(values), abs_tol=1e-12, rel_tol=0)
        index += len(seeds)
    assert not rows
    print("Full-alignment errors agree with direct column counts.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    verify(parser.parse_args().directory)
