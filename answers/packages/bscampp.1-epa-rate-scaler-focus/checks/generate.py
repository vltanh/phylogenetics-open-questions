#!/usr/bin/env python3
"""Write both deterministic reference and query fixtures to an output directory."""
import argparse
import random
from pathlib import Path


def generate(n, directory):
    directory.mkdir(parents=True, exist_ok=True)
    rng = random.Random(73337)
    taxa = [f"t{i}" for i in range(n)]

    def clade(labels):
        if len(labels) == 1:
            return labels[0] + ":0.12"
        midpoint = len(labels) // 2
        return f"({clade(labels[:midpoint])},{clade(labels[midpoint:])}):0.12"

    cuts = (0, n // 3, 2 * n // 3, n)
    branches = ",".join(clade(taxa[a:b]) for a, b in zip(cuts, cuts[1:]))
    (directory / "tree.nwk").write_text(f"({branches});\n")

    sequences = {}
    for taxon in taxa:
        # Draw the two blocks in this order. The first block always uses one
        # random draw per site and consumes an extra draw on mutation.
        first = "".join(
            "ACGT"[j % 4] if rng.random() < 0.98 else rng.choice("ACGT")
            for j in range(20)
        )
        second = "".join(rng.choice("ACGT") for _ in range(20))
        sequences[taxon] = first + second
    (directory / "reference.fasta").write_text(
        "".join(f">{name}\n{sequence}\n" for name, sequence in sequences.items())
    )

    first_query = f">q1\n{sequences['t0'][:20]}{'-' * 20}\n"
    second_query = f">q2\n{'-' * 20}{sequences[f't{n//2}'][20:]}\n"
    (directory / "q1.fasta").write_text(first_query)
    (directory / "q2.fasta").write_text(second_query)
    (directory / "batch.fasta").write_text(first_query + second_query)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("outdir", type=Path)
    args = parser.parse_args()
    for size in (2000, 2001):
        generate(size, args.outdir / str(size))
