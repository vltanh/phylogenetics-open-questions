#!/usr/bin/env python3
"""Replay the controlled and public examples with pinned EPA-ng builds."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from generate import generate


def run(binary, ref, tree, query, model, mode="auto", threads=1, exhaustive=False):
    with TemporaryDirectory() as work:
        cmd = [binary, "-s", ref, "-t", tree, "-q", query, "-m", model,
               "-T", str(threads), "-w", work, "--rate-scalers", mode,
               "--filter-min", "1", "--filter-max", "1", "--precision", "12"]
        if exhaustive:
            cmd.append("--no-heur")
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if proc.returncode:
            raise RuntimeError(f"{cmd}\n{proc.stdout}")
        doc = json.loads((Path(work) / "epa_result.jplace").read_text(), parse_float=str)
        assert doc["fields"][:3] == ["edge_num", "likelihood", "like_weight_ratio"]
        rows = {}
        for p in doc["placements"]:
            (name,) = p["n"]
            (row,) = p["p"]
            assert name not in rows
            rows[name] = dict(zip(("edge", "score", "weight"), row))
        return rows, doc["tree"]


def replay(args, work):
    result = {}
    trees = {}

    def record(key, results):
        rows, tree = results
        assert tree == trees.setdefault(key, tree)
        return rows

    synthetic = result["synthetic"] = {}
    first = result["control"] = {}
    for n in (2000, 2001):
        src = work / str(n)
        generate(n, src)
        for source, binary, modes in (("stock", args.stock, ("auto", "on", "off")),
                                      ("stride", args.stride, ("auto", "on", "off")),
                                      ("bundled", args.bundled, ("auto",))):
            for mode in modes:
                for shape in ("batch", "q2", "q1"):
                    key = f"{source}-{mode}-{n}-{shape}"
                    rows = record(n, run(binary, src / "reference.fasta", src / "tree.nwk",
                                         src / f"{shape}.fasta", "GTR+G4{0.5}", mode, exhaustive=True))
                    if "q1" in rows:
                        first[key] = rows["q1"]
                    if "q2" in rows:
                        target = re.search(rf"[(,]t{n//2}:[^{{}}]+\{{(\d+)\}}", trees[n])
                        synthetic[key] = dict(rows["q2"], target_edge=int(target[1]))

    ref = work / "reference.fasta"
    ref.write_bytes(gzip.decompress((args.data / "ref10000.fa.gz").read_bytes()))
    tree = args.data / "ref10000.fasttree.tre"
    model = args.data / "aln_dna.fa.raxml.bestModel"
    batch = gzip.decompress((args.data / "query100.fa.gz").read_bytes()).decode()
    records = [">" + rec for rec in batch.split(">")[1:]]
    names = [rec[1:].splitlines()[0] for rec in records]
    assert len(set(names)) == len(names)
    short = work / "short.fasta"
    short.write_text("".join(records[:12]))
    full = work / "full.fasta"
    full.write_text(batch)
    public = result["public_example"] = {}
    complete = result["complete"] = {}
    singleton = []
    for i, rec in enumerate(records):
        q = work / f"query{i}.fasta"
        q.write_text(rec)
        singleton.append(q)
    for source, binary in (("stock", args.stock), ("fixed", args.stride)):
        for shape, q in (("batch", short), ("singleton", singleton[0])):
            public[f"{source}-{shape}"] = record("public", run(binary, ref, tree, q, model, threads=3))

        def one(q):
            rows, newick = run(binary, ref, tree, q, model)
            assert newick == trees["public"]
            return rows

        complete[f"{source}-batch"] = one(full)
        assert set(complete[f"{source}-batch"]) == set(names)
        print(f"{source} batch finished", flush=True)
        singles = complete[f"{source}-singleton"] = {}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for name, rows in zip(names, pool.map(one, singleton), strict=True):
                assert list(rows) == [name]
                singles.update(rows)
        print(f"{source} singleton runs finished", flush=True)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "stride", "bundled", "data", "output"):
        parser.add_argument(key, type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    for key in ("stock", "stride", "bundled"):
        setattr(args, key, getattr(args, key).resolve(strict=True))
    assert hashlib.sha256(args.bundled.read_bytes()).hexdigest() == (
        "7f7115a190003972cdea5e76d6aa7e4eb5839792769ea2f7b468233da404f564")
    with TemporaryDirectory() as d:
        result = replay(args, Path(d))
    with args.output.open("x") as f:
        json.dump(result, f, indent=2, sort_keys=True)
        f.write("\n")
