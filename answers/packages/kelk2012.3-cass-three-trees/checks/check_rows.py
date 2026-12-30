"""Compare every explored CASS attachment in Lean with direct graph enumeration."""

import json
import subprocess
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path

import verify as v
import wiring


def check(d):
    t = wiring.Tape(d["size"], list(map(tuple, d["edges"])), d["tags"])
    assert len(t.arcs) == len(t.tags)
    direct = set(wiring.rows(t))
    lean = {tuple(map(tuple, r)) for r in d["rows"]}
    assert lean == direct
    assert len(lean) == len(d["rows"]) == 2 ** d["left"]
    x = d["x"]
    assert x == 0 or x in d["active"]
    assert {z for z in t.tags if z} == set(d["active"]) - {x}
    good = []
    shots = 0
    for i, j in combinations_with_replacement(range(len(t.arcs)), 2):
        shots += 1
        child = wiring.hang(t, x, i, j)
        real = set(wiring.rows(child))
        expected = {
            wiring.attach_row(r, x, i, j, c) for c in (False, True) for r in lean
        }
        assert real == expected
        sig = sum(1 << z for z in {v for row in real for _, v in row})
        assert sig == (d["choice"][i] | d["choice"][j])
        if v.represents(child.graph(), d["need"]):
            good.append([i, j])
    assert good == d["allowed"]
    return shots


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    output = subprocess.check_output(
        ["lake", "env", "lean", str(here / "Rows.lean")],
        cwd=here.parent / "lean",
        text=True,
    )
    counts = Counter()
    for line in output.splitlines():
        d = json.loads(line)
        counts[d["left"], "pairs"] += check(d)
        counts[d["left"], "states"] += 1
    assert all(counts[k, "states"] > 0 for k in range(3))
    print(
        "Direct rows, masks and membership agree on all attachment states",
        sorted(counts.items()),
    )
