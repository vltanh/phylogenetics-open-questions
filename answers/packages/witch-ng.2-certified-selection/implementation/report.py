"""Check the trial ledger and reproduce the tables in the paper."""
import argparse
from collections import defaultdict
import csv
from pathlib import Path
import random
import re
from statistics import median

MODES = [(0, 0), (4, 0), (12, 0), (16, 0), (12, 8)]
PANELS = [(256, 128, p, range(20261, 20264)) for p in (0.05, 0.15, 0.30)]
PANELS += [(512, 192, 0.15, [20264]), (128, 416, 0.15, [20265])]


def summarize(path, repeats=3):
    assert repeats > 0
    ledger = {}
    with path.open(newline="") as stream:
        for row in csv.DictReader(stream):
            def decode(k, v):
                if k == "alignment":
                    assert re.fullmatch(r"[0-9a-f]{64}", v)
                    return v
                if k in {"noise", "seconds", "scoring", "f1"}:
                    return float(v)
                return int(v)
            r = {k: decode(k, v) for k, v in row.items()}
            key = tuple(r[k] for k in ("size", "queries", "noise", "seed", "trial", "budget", "minimum"))
            assert key not in ledger
            ledger[key] = r
    for n, q, noise, seeds in PANELS:
        rows, audits = defaultdict(list), defaultdict(list)
        for seed in seeds:
            unique = {}
            for trial in range(repeats):
                order = MODES.copy()
                random.Random(seed + trial).shuffle(order)
                control = ledger[n, q, noise, seed, trial, 0, 0]
                for b, d in MODES:
                    r = ledger.pop((n, q, noise, seed, trial, b, d))
                    assert r["position"] == order.index((b, d))
                    assert 0 < r["scoring"] <= r["seconds"]
                    assert 0 <= r["correct"] <= min(r["truth"], r["called"])
                    assert r["f1"] == round(2 * r["correct"] / (r["called"] + r["truth"]), 8)
                    assert r["same_bytes"] == 1
                    assert all(r[k] == control[k] for k in ("models", "truth", "reference_hits"))
                    assert 0 <= r["recovered_hits"] <= r["reference_hits"] <= 10 * q
                    if not b:
                        assert r["recovered_hits"] == r["reference_hits"]
                    h, weak = r["models"], r["fallbacks"]
                    assert 0 <= weak <= (q if d else 0)
                    assert r["comparisons"] == weak * h + (q - weak) * min(h, b or h)
                    if trial:
                        first = unique[b, d]
                        for k in ("models", "comparisons", "fallbacks", "alignment", "truth", "called",
                                  "correct", "reference_hits", "recovered_hits"):
                            assert first[k] == r[k], (n, q, seed, noise, b, d, trial, k)
                    else:
                        unique[b, d] = r
                        audits[b, d].append(r)
                    rows[b, d].append(r)
        baseline = rows[0, 0]
        for mode in MODES:
            samples = rows[mode]
            once = audits[mode]

            def total(k):
                return sum(r[k] for r in once)
            ratios = [a["seconds"] / z["seconds"] for a, z in zip(baseline, samples)]
            assert len({r["models"] for r in once}) == 1
            yield dict(n=n, q=q, noise=noise, h=once[0]["models"], b=mode[0], d=mode[1],
                       pairs=total("comparisons") / (q * len(once)), weak=total("fallbacks"),
                       seconds=median(r["seconds"] for r in samples), speed=median(ratios),
                       low=min(ratios), high=max(ratios),
                       f1=2 * total("correct") / (total("truth") + total("called")),
                       hits=total("recovered_hits") / total("reference_hits"))
    assert not ledger


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", nargs="?", type=Path, default=Path(__file__).with_name("timings.csv"))
    parser.add_argument("--repeats", type=int, default=3)
    args = parser.parse_args()
    print("rows queries noise models budget minimum comparisons/query weak seconds speed min max F1 recall")
    for entry in summarize(args.path, args.repeats):
        print("{n} {q} {noise:.2f} {h} {b} {d} {pairs:.2f} {weak} {seconds:.3f} {speed:.2f} "
              "{low:.2f} {high:.2f} {f1:.5f} {hits:.4f}".format(**entry))
