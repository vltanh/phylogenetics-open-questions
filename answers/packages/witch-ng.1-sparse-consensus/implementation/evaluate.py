"""Measure dense and sparse consensus in otherwise identical WITCH-NG add runs."""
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


def inputs(folder, seed, size, queries, width, noise):
    rng = random.Random(seed)
    alphabet = "ACGT"

    def mutate(row, p):
        return "".join(rng.choice(alphabet.replace(x, "")) if rng.random() < p else x for x in row)

    origin = "".join(rng.choices(alphabet, k=width))
    groups = [mutate(origin, 0.27) for _ in range(max(1, size // 16))]
    backbone = {}
    for i in range(size):
        row = mutate(groups[i // 16], 0.055)
        backbone[f"b{i}"] = "".join("-" if rng.random() < 0.04 else x for x in row)
    fragments, columns = {}, {}
    for j in range(queries):
        row = mutate(rng.choice(groups), noise)
        length = rng.randint(width // 2, width)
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


def run(directory, binary, data, mode, threads):
    directory.mkdir()
    parent = directory.parent
    models = directory / "models"
    output = directory / "alignment.fa"
    command = [str(binary), "add", "--threads", str(threads), "-i", str(parent / "fragments.fa"),
               "-b", str(parent / "backbone.fa"), "-t", str(parent / "guide.nwk"),
               "-e", str(models), "-o", str(output)]
    env = {k: v for k, v in os.environ.items() if not k.startswith("WITCH_")}
    env["WITCH_MATCHER"] = mode
    env["RUST_LOG"] = "info"
    log = directory / "run.log"
    with log.open("x") as out:
        start = time.perf_counter_ns()
        subprocess.run(command, env=env, stdout=out, stderr=subprocess.STDOUT, check=True)
        elapsed = time.perf_counter_ns() - start
    hits = re.findall(r"matching_ns=(\d+)", log.read_text())
    assert len(hits) == 1
    h = len(json.loads((models / "melt.json").read_text())["metadata"])
    return dict(models=h, wall_ns=elapsed, matching_ns=int(hits[0]),
                sha256=hashlib.sha256(output.read_bytes()).hexdigest(), **quality(data, output))


def experiment(directory, binary, case, repeats, threads):
    directory.mkdir()
    seed, size, queries, width, noise = case
    data = inputs(directory, *case)
    check = run(directory / "audit", binary, data, "check", threads)
    records = []
    for trial in range(repeats):
        modes = ["dense", "sparse"]
        if (seed + trial) % 2:
            modes.reverse()
        for order, mode in enumerate(modes):
            result = run(directory / f"{trial}_{mode}", binary, data, mode, threads)
            assert result["models"] == check["models"]
            record = dict(seed=seed, size=size, queries=queries, width=width, noise=noise,
                          trial=trial, position=order, method=mode, **result, audit=check["sha256"])
            records.append(record)
            print(directory.name, trial, mode, round(result["wall_ns"] / 1e9, 4),
                  round(result["matching_ns"] / 1e6, 2), result["sha256"] == check["sha256"], flush=True)
    return records


CASES = [(seed, n, q, w, p)
         for n, q, w, p in [(16, 128, 240, 0.15), (16, 64, 960, 0.15),
                            (64, 96, 480, 0.15), (256, 128, 240, 0.15),
                            (128, 64, 480, 0.3)]
         for seed in (20331, 20332, 20333)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--repeats", type=int, default=4)
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=False)
    with (args.directory / "timings.csv").open("x") as stream:
        for i, case in enumerate(CASES):
            rows = experiment(args.directory / f"case{i}", args.binary, case, args.repeats, args.threads)
            if i == 0:
                writer = csv.DictWriter(stream, fieldnames=rows[0].keys(), lineterminator="\n")
                writer.writeheader()
            writer.writerows(rows)
            stream.flush()
