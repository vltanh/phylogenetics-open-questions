"""Rebuild paired timing summaries and check the recorded identities."""
from argparse import ArgumentParser
import csv
from pathlib import Path
import re
from statistics import median
from evaluate import CASES


def ledger(path, fields):
    results = {}
    with path.open(newline="") as stream:
        for row in csv.DictReader(stream):
            key = tuple(row[k] for k in fields)
            assert key not in results
            results[key] = row
    return results


def stats(pairs):
    ratios = [a / b for a, b in pairs]
    return median(a for a, b in pairs), median(b for a, b in pairs), median(ratios), min(ratios), max(ratios)


def pipeline(path, repeats=4):
    records = ledger(path, ("seed", "size", "width", "trial", "method"))
    groups = {}
    assert repeats > 0
    for seed, n, q, width, noise in CASES:
        fingerprint = None
        for trial in range(repeats):
            pair = []
            for i, method in enumerate(("dense", "sparse")):
                row = records.pop((str(seed), str(n), str(width), str(trial), method))
                assert int(row["position"]) == (i + trial + seed) % 2
                assert int(row["queries"]) == q and float(row["noise"]) == noise
                assert re.fullmatch(r"[a-f0-9]{64}", row["sha256"])
                assert row["audit"] == row["sha256"]
                signature = tuple(row[k] for k in ("models", "sha256", "truth", "called", "correct"))
                if fingerprint is None:
                    fingerprint = signature
                assert signature == fingerprint
                true, called, correct = map(int, signature[2:])
                assert 0 <= correct <= min(true, called)
                assert round(2 * correct / (true + called), 8) == float(row["f1"])
                wall, kernel = int(row["wall_ns"]), int(row["matching_ns"])
                assert 0 < kernel < wall
                pair.append((kernel / 1e6, wall / 1e9))
            key = n, q, width, noise, int(fingerprint[0])
            groups.setdefault(key, []).append(pair)
    assert not records
    for key, pairs in groups.items():
        yield key, stats([(a[0], b[0]) for a, b in pairs]), stats([(a[1], b[1]) for a, b in pairs])


def grids(path):
    rows = ledger(path, ("shape", "side", "trial", "method"))
    for kind, sides in [("band", (256, 512, 1024, 2048, 4096)), ("full", (128, 256, 512))]:
        for n in sides:
            counts = n * n if kind == "full" else sum(n - d for d in (0, 1, 4, 16, 64))
            pairs = []
            for trial in range(1, 7):
                pair = []
                for i, method in enumerate(("dense", "sparse")):
                    r = rows.pop((kind, str(n), str(trial), method))
                    assert int(r["position"]) == (i + trial) % 2
                    assert int(r["keys"]) == counts and int(r["ns"]) > 0
                    pair.append(int(r["ns"]) / 1e6)
                pairs.append(pair)
            yield kind, n, counts, stats(pairs)
    assert not rows


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parent = Path(__file__).parent
    parser.add_argument("--pipeline", type=Path, default=parent / "timings.csv")
    parser.add_argument("--grids", type=Path, default=parent / "grids.csv")
    parser.add_argument("--repeats", type=int, default=4)
    args = parser.parse_args()
    print("rows queries width noise profiles | matching ms | total seconds")
    print("Each timing group gives dense, sparse, paired speedup, minimum, maximum")
    for key, kernel, total in pipeline(args.pipeline, args.repeats):
        print(*key, "|", *(round(x, 4) for x in kernel), "|", *(round(x, 4) for x in total))
    print("shape side keys | matching ms")
    for kind, side, count, times in grids(args.grids):
        print(kind, side, count, "|", *(round(x, 4) for x in times))
