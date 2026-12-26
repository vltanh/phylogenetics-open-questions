"""Cross-check the saved ledgers and small cases for pair counting."""
from collections import defaultdict
import csv
from pathlib import Path
import sys
from unittest.mock import patch

from evaluate import inputs, quality, words
from math import comb
from report import summarize


def small():
    assert words("a-aAaAaAaA?CGT") == {"AAAAAAAA"}
    assert not words("ACTG?ACTG")
    # Query x inserts a singleton before the second backbone site. Query y
    # has a different insertion at the same displayed position.
    data = ({"r": "AC"}, {"x": "AGC", "y": "ATC"}, {"x": [0, None, 1], "y": [0, None, 1]})
    for x, y, called, correct in [("AgC", "AtC", 6, 6), ("AGC", "ATC", 7, 6),
                                  ("AGC", "atC", 4, 4), ("AGc", "ATc", 4, 3)]:
        with patch.object(Path, "read_text", return_value=f">r\nA-C\n>x\n{x}\n>y\n{y}\n"):
            output = quality(data, Path("test"))
        assert output == dict(truth=6, called=called, correct=correct,
                              f1=round(2 * correct / (6 + called), 8))


def check(directory):
    timing = directory / "timings.csv"
    keys = ("size", "queries", "noise", "seed", "budget", "minimum")

    def key(row):
        return tuple(float(row[k]) for k in keys)

    with timing.open() as stream:
        trials = {key(r): r for r in csv.DictReader(stream) if r["trial"] == "0"}
    loss = defaultdict(list)
    errors = defaultdict(list)
    known = {}
    with (directory / "replay.csv").open() as stream:
        for r in csv.DictReader(stream):
            a = trials.pop(key(r))
            assert r["full_hits"] == a["reference_hits"] and r["retained"] == a["recovered_hits"]
            assert int(r["reports"]) <= int(a["comparisons"])
            mean, worst = float(r["mean_lost"]), float(r["max_lost"])
            assert 0 <= mean <= worst <= 1 + 1e-12
            n, q, p, seed, b, d = key(r)
            loss[n, q, p, b, d].append((mean, worst))
            if (seed, n) not in known:
                with patch.object(Path, "write_text"):
                    backbone, _, _ = inputs(Path(), int(seed), int(n), int(q), p)
                known[seed, n] = sum(comb(len(col) - col.count("-"), 2)
                                     for col in zip(*backbone.values()))
            shared = known[seed, n]
            match = int(a["correct"]) + shared
            fn = 1 - match / (int(a["truth"]) + shared)
            fp = 1 - match / (int(a["called"]) + shared)
            errors[n, q, p, b, d].append((fn, fp))
    assert not trials
    for r in summarize(timing):
        panel = tuple(r[k] for k in ("n", "q", "noise", "b", "d"))
        group = loss.pop(panel)
        r["spfn"], r["spfp"] = [sum(values) / len(values) for values in zip(*errors[panel])]
        r["error"] = (r["spfn"] + r["spfp"]) / 2
        r["lost"] = sum(a for a, _ in group) / len(group)
        r["worst"] = max(m for _, m in group)
        yield r
    assert not loss


if __name__ == "__main__":
    small()
    folder = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent
    print("rows noise budget minimum mean_lost max_lost SPFN SPFP avg_error")
    for r in check(folder):
        print("{n} {noise:.2f} {b} {d} {lost:.7g} {worst:.7g} {spfn:.6f} {spfp:.6f} {error:.6f}".format(**r))
