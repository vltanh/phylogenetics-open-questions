"""Larger tables with a separate check of the combinatorial lower bound."""
import itertools
import json
import subprocess
import sys
from pathlib import Path

from check import confirm, distance, witness
from mqc import cores, packing, reports, solve
from sample import sample


def large():
    return itertools.product((20, 24, 28), (1, 5, 10))


def run():
    for n, p in large():
        out = subprocess.check_output(
            [sys.executable, "-B", __file__, str(n), str(p)], text=True)
        print(out.strip(), flush=True)


def check(path):
    rows = [json.loads(line) for line in Path(path).read_text().splitlines()]
    for row, (n, p) in zip(rows, large(), strict=True):
        assert (row["n"], row["rate"], row["seed"], row["method"]) == (n,p,0,"anchor-pack")
        digits = sample(n, p, 0)
        blocks = list(packing(cores(reports(n, digits), n)))
        confirm(n, digits, blocks)
        assert len(blocks) == row["offset"]
        if row["status"] == "optimal":
            assert row["seconds"] <= 30
            loss = distance(witness(n, row), digits)
            assert row["loss"] == loss
            if loss != len(blocks):
                raise ValueError('Packing leaves a gap')
            print(n, p, loss, len(blocks), row["seconds"])
        else:
            assert row["status"] == "timeout" and "loss" not in row
            print(n, p, "timeout", len(blocks))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    if len(sys.argv) == 1:
        run()
    elif len(sys.argv) == 2:
        check(sys.argv[1])
    else:
        n, p = map(int, sys.argv[1:])
        row = solve(n, sample(n, p, 0), "anchor-pack", 30.0)
        print(json.dumps(dict(n=n, rate=p, seed=0, method="anchor-pack", **row),
                         separators=(",", ":")))
