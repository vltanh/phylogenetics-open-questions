"""Matched end-to-end WITCH-NG trials on generated alignments with known columns."""
import argparse
from collections import Counter
import csv
import hashlib
import json
import os
from pathlib import Path
import random
import re
import subprocess
import time


def read(path):
    records = {}
    for line in path.read_text().splitlines():
        if line.startswith(">"):
            label = line[1:]
            assert label not in records
            records[label] = ""
        else:
            records[label] += line.strip()
    return records


def write(path, data):
    path.write_text("".join(f">{k}\n{v}\n" for k, v in data.items()))


def tree(names):
    if len(names) == 1:
        return names[0]
    m = len(names) // 2
    return "(" + tree(names[:m]) + "," + tree(names[m:]) + ")"


def inputs(folder, seed, size, queries, noise):
    rng = random.Random(seed)
    alphabet = "ACGT"
    width = 240

    def mutate(row, p):
        return "".join(rng.choice(alphabet.replace(x, "")) if rng.random() < p else x for x in row)

    origin = "".join(rng.choices(alphabet, k=width))
    groups = [mutate(origin, 0.27) for _ in range(size // 16)]
    backbone = {}
    for i in range(size):
        row = mutate(groups[i // 16], 0.055)
        backbone[f"b{i}"] = "".join("-" if rng.random() < 0.04 else x for x in row)
    fragments, columns = {}, {}
    for j in range(queries):
        row = mutate(rng.choice(groups), noise)
        length = rng.randint(65, width)
        start = rng.randint(0, width - length)
        key = f"q{j}"
        seq, truth = [], []
        for i in range(start, start + length):
            if rng.random() < 0.04:
                seq.append(rng.choice(alphabet))
                truth.append(None)
            if rng.random() > 0.08:
                seq.append(row[i])
                truth.append(i)
        fragments[key] = "".join(seq)
        columns[key] = truth
    write(folder / "backbone.fa", backbone)
    write(folder / "fragments.fa", fragments)
    (folder / "guide.nwk").write_text(tree(list(backbone)) + ";\n")
    (folder / "columns.json").write_text(json.dumps(columns))
    return backbone, fragments, columns


def quality(data, path):
    """Count residue pairs involving a query. Lowercase letters are singletons."""
    backbone, fragments, columns = data
    predicted = read(path)
    assert set(predicted) == set(backbone) | set(fragments)
    assert len(set(map(len, predicted.values()))) == 1
    truth, calls, matched = Counter(), Counter(), Counter()
    sites = [i for i, col in enumerate(zip(*(predicted[k] for k in backbone)))
             if any(x != "-" for x in col)]
    for k, seq in backbone.items():
        assert "".join(predicted[k][i] for i in sites) == seq
        for j, ch in enumerate(seq):
            if ch != "-":
                truth[j] += 1
                calls[sites[j]] += 1
                matched[j, sites[j]] += 1
    actual = estimated = correct = 0
    for k, seq in fragments.items():
        row = predicted[k]
        assert row.replace("-", "").upper() == seq
        index = 0
        for site, ch in enumerate(row):
            if ch == "-":
                continue
            j = columns[k][index]
            index += 1
            if j is not None:
                actual += truth[j]
                truth[j] += 1
            if ch.isupper():
                estimated += calls[site]
                calls[site] += 1
                if j is not None:
                    correct += matched[j, site]
                    matched[j, site] += 1
    return dict(truth=actual, called=estimated, correct=correct,
                f1=round(2 * correct / (actual + estimated), 8))


def words(sequence):
    return {s[i:i+8] for s in re.findall("[A-Z]+", sequence.upper().replace("-", ""))
            for i in range(len(s) - 7)}


def audit_routes(data, models, routes, b, minimum):
    rows = list(map(words, read(models / "subsets/0.afa").values()))
    ranges = [m["sequence_range"] for m in json.loads((models / "melt.json").read_text())["metadata"]]
    assert len(data[1]) == len(routes)
    for query, route in zip(data[1].values(), routes):
        key = words(query)
        votes = [len(row & key) for row in rows]
        scores = [max(votes[lo:hi]) for lo, hi in ranges]
        limit = len(ranges) if max(votes) < minimum else b
        wanted = sorted(range(len(ranges)), key=lambda i: (-scores[i], i))[:limit]
        assert route == sorted(wanted) and 0 in route


def run(folder, binary, data, budget, threads, trace=False, minimum=0):
    folder.mkdir()
    parent = folder.parent
    models = folder / "models"
    out = folder / "result.fa"
    cmd = [str(binary), "add", "--threads", str(threads), "-i", str(parent / "fragments.fa"),
           "-b", str(parent / "backbone.fa"), "-t", str(parent / "guide.nwk"),
           "-e", str(models), "-o", str(out)]
    env = {k: v for k, v in os.environ.items() if not k.startswith("WITCH_")}
    env["RUST_LOG"] = "info"
    if budget:
        env["WITCH_BUDGET"] = str(budget)
    env["WITCH_MIN_OVERLAP"] = str(minimum)
    if trace:
        env["WITCH_SELECTION_LOG"] = str(folder / "selected.json")
        env["WITCH_ROUTE_LOG"] = str(folder / "routes.json")
    with (folder / "run.log").open("w") as stream:
        start = time.perf_counter()
        subprocess.run(cmd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                       check=True)
        wall = time.perf_counter() - start
    log = (folder / "run.log").read_text()
    text = re.sub(r"\x1b\[[0-9;]*m", "", log)
    t, unit = re.search(r"adjusted bitscore calculation\) took ([0-9.]+)([µa-z]+)", text).groups()
    scoring = float(t) * {"s": 1, "ms": 0.001, "µs": 0.000001}[unit]
    h = len(json.loads((models / "melt.json").read_text())["metadata"])
    q = len(data[1])
    count, fallbacks = q * h, 0
    if budget and budget < h:
        match = re.search(r"comparisons=(\d+) batches=\d+ fallbacks=(\d+)", text)
        count, fallbacks = map(int, match.groups())
        assert count == q * budget + fallbacks * (h - budget)
        assert minimum or not fallbacks
        if trace:
            routes = json.loads((folder / "routes.json").read_text())
            audit_routes(data, models, routes, budget, minimum)
            assert sum(map(len, routes)) == count
    else:
        assert "budgeted search" not in text
    return dict(models=h, comparisons=count, fallbacks=fallbacks, seconds=round(wall, 6),
                scoring=round(scoring, 6), **quality(data, out),
                alignment=hashlib.sha256(out.read_bytes()).hexdigest())


def matched(case, options, seed, size, queries, noise):
    case.mkdir()
    data = inputs(case, seed, size, queries, noise)
    budgets = ((0, 0), (4, 0), (12, 0), (16, 0), (12, 8))
    records = []
    for trial in range(options.repeats):
        order = list(budgets)
        random.Random(seed + trial).shuffle(order)
        for pos, (b, minimum) in enumerate(order):
            binary = options.modified if b else options.baseline
            row = run(case / f"trial{trial}_{b}_{minimum}", binary, data, b, options.threads, minimum=minimum)
            records.append(dict(seed=seed, size=size, queries=queries, noise=noise,
                                trial=trial, position=pos, budget=b, minimum=minimum, **row))
            print(case.name, trial, b, minimum, row["seconds"], row["f1"], flush=True)
    h = records[0]["models"]
    reference = {}
    for b, minimum in budgets:
        name = case / f"audit_{b}_{minimum}"
        row = run(name, options.modified, data, b or h, options.threads, trace=True, minimum=minimum)
        all_hits = json.loads((name / "selected.json").read_text())
        assert len(all_hits) == queries
        hits = [{i for i, _ in entries} for entries in all_hits]
        assert all(len(x) == len(y) and len(x) <= 10 for x, y in zip(hits, all_hits))
        if b and b < h:
            routes = json.loads((name / "routes.json").read_text())
            assert all(x <= set(r) for x, r in zip(hits, routes))
            assert all((u & set(route)) == (u & v)
                       for u, v, route in zip(reference[0, 0], hits, routes))
        reference[b, minimum] = hits
        matches = sum(len(u & v) for u, v in zip(hits, reference[0, 0]))
        total = sum(map(len, reference[0, 0]))
        for r in records:
            if (r["budget"], r["minimum"]) == (b, minimum):
                assert all(r[k] == row[k] for k in ("models", "comparisons", "fallbacks", "truth"))
                r.update(reference_hits=total, recovered_hits=matches,
                         same_bytes=int(row["alignment"] == r["alignment"]))
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("modified", type=Path)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--repeats", type=int, default=3)
    args = parser.parse_args()
    args.destination.mkdir(parents=True, exist_ok=False)
    cases = [(seed, 256, 128, noise)
             for noise in (0.05, 0.15, 0.30) for seed in (20261, 20262, 20263)]
    cases += [(20264, 512, 192, 0.15), (20265, 128, 416, 0.15)]
    with (args.destination / "timings.csv").open("x") as stream:
        writer = None
        for i, case in enumerate(cases):
            rows = matched(args.destination / f"case{i}", args, *case)
            if writer is None:
                writer = csv.DictWriter(stream, fieldnames=rows[0].keys(), lineterminator="\n")
                writer.writeheader()
            writer.writerows(rows)
            stream.flush()


if __name__ == "__main__":
    main()
