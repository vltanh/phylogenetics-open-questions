"""Single-run timings and exact planted homology scores for artificial proteins."""

import argparse
from collections import Counter
import csv
from pathlib import Path
from random import Random
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

from mafft_poa import guide_and_align, read_clustal

ALPHABET = "ACDEFGHIKLMNPQRSTVWY"


def family(n, divergence, seed):
    rng = Random(seed)
    ancestor = [rng.choice(ALPHABET) for _ in range(110)]
    records, coordinates = [], []
    for i in range(n):
        source = list(ancestor)
        for j in range(i % 4, len(source), 13):
            source[j] = ALPHABET[(ALPHABET.index(source[j]) + 1 + i % 4) % 20]
        seq, sites = [], []
        for j, a in enumerate(source):
            if rng.random() < divergence / 7:
                seq.append(rng.choice(ALPHABET))
                sites.append(-(i * len(source) + j + 1))
            if rng.random() >= divergence / 6:
                seq.append(rng.choice(ALPHABET) if rng.random() < divergence else a)
                sites.append(j)
        records.append((f"q{i + 1}", "".join(seq)))
        coordinates.append(iter(sites))
    return records, coordinates


def pair_score(rows, coordinates):
    if len(set(map(len, rows))) != 1:
        raise ValueError("Ragged alignment")
    predicted = recovered = 0
    occupancies = Counter()
    for column in zip(*rows):
        seen = Counter(next(coordinates[i]) for i, residue in enumerate(column) if residue != "-")
        occupancies.update(seen)
        size = sum(seen.values())
        predicted += size * (size - 1) // 2
        recovered += sum(size * (size - 1) // 2 for size in seen.values())
    truth = sum(size * (size - 1) // 2 for size in occupancies.values())
    return f"{recovered / predicted:.6f}", f"{recovered / truth:.6f}"


def stock_poa(records, poa, matrix, workspace):
    source = workspace / "direct.fa"
    source.write_text("".join(f">{name}\n{seq}\n" for name, seq in records))
    target = workspace / "direct.aln"
    with (workspace / "direct.log").open("w") as log:
        subprocess.run(
            [str(poa), "-read_fasta", str(source), "-do_global", "-do_progressive",
             "-preserve_seqorder", "-clustal", str(target), str(matrix)],
            cwd=workspace, text=True, stdout=subprocess.DEVNULL, stderr=log, check=True,
        )
    return read_clustal(target, [seq for _, seq in records])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mafft", type=Path, required=True)
    parser.add_argument("--poa", type=Path, required=True)
    parser.add_argument("--matrix", type=Path, required=True)
    parser.add_argument("--scratch", type=Path, required=True)
    args = parser.parse_args()
    mafft, poa, matrix = (p.resolve() for p in (args.mafft, args.poa, args.matrix))
    args.scratch.mkdir(parents=True, exist_ok=True)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("n", "seed", "divergence", "method", "seconds", "precision", "recall"))
    for n in (24, 96, 192):
        for seed, divergence in ((3104, 0.09), (7109, 0.29)):
            for method in ("stock", "6mer", "parttree"):
                records, truth = family(n, divergence, seed)
                with TemporaryDirectory(dir=args.scratch) as scratch:
                    work = Path(scratch).resolve()
                    start = perf_counter()
                    if method == "stock":
                        rows = stock_poa(records, poa, matrix, work)
                    else:
                        rows = guide_and_align(records, mafft, poa, matrix, work, method)
                    elapsed = perf_counter() - start
                precision, recall = pair_score(rows, truth)
                writer.writerow((n, seed, divergence, method, f"{elapsed:.4f}", precision, recall))
                sys.stdout.flush()


if __name__ == "__main__":
    main()
