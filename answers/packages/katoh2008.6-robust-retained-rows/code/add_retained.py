"""Add FASTA queries to a fixed backbone with optional robust anchor reports."""

import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import sys

from robust import certify, render


def read_fasta(path):
    records = []
    name = None
    pieces = []
    for line in path.read_text().splitlines():
        if line.startswith(">"):
            if name is not None:
                records.append((name, "".join(pieces)))
            name = line[1:]
            pieces = []
        elif line.strip():
            if name is None:
                raise ValueError(f"missing FASTA header in {path}")
            pieces.append("".join(line.split()))
    if name is not None:
        records.append((name, "".join(pieces)))
    return records


def make_profile(backbone, alphabet, match, mismatch):
    profile = []
    for residues in zip(*backbone):
        counts = Counter(residue.upper() for residue in residues if residue != "-")
        total = sum(counts.values())
        profile.append({
            letter: (counts[letter] * match + (total - counts[letter]) * mismatch) / total if total else 0
            for letter in alphabet
        })
    return profile


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backbone", type=Path, help="aligned FASTA")
    parser.add_argument("queries", type=Path, help="ungapped FASTA")
    parser.add_argument("--radius", type=int, default=1)
    parser.add_argument("--alphabet", default="ABCDEFGHIJKLMNOPQRSTUVWXYZ*")
    parser.add_argument("--match", type=Fraction, default=Fraction(2))
    parser.add_argument("--mismatch", type=Fraction, default=Fraction(-1))
    parser.add_argument("--gap-open", type=Fraction, default=Fraction(3))
    parser.add_argument("--gap-extend", type=Fraction, default=Fraction(1))
    parser.add_argument("--reject", type=Fraction, default=Fraction(0))
    parser.add_argument("--report", type=Path, help="write query anchors and exact regret as JSON")
    args = parser.parse_args()

    backbone = read_fasta(args.backbone)
    queries = read_fasta(args.queries)
    if not backbone or len({len(row) for _, row in backbone}) != 1:
        parser.error("backbone must contain rows of equal length")
    alphabet = tuple(dict.fromkeys(args.alphabet.upper()))
    if "-" in alphabet or not alphabet:
        parser.error("the alphabet must be nonempty and cannot contain the gap symbol")
    for _, row in backbone:
        if set(row.upper()) - set(alphabet) - {"-"}:
            parser.error("backbone contains a symbol outside the alphabet")
    for _, row in queries:
        if set(row.upper()) - set(alphabet):
            parser.error("query contains a gap or a symbol outside the alphabet")

    core_rows = [row for _, row in backbone]
    raw_queries = [row for _, row in queries]
    profile = make_profile(core_rows, alphabet, args.match, args.mismatch)
    certificates = [
        certify(query.upper(), profile, alphabet, args.radius, args.gap_open, args.gap_extend, args.reject)
        for query in raw_queries
    ]
    alignment = render(core_rows, raw_queries, [certificate.kept for certificate in certificates])
    for (name, _), row in zip(backbone + queries, alignment):
        print(f">{name}\n{row}")
    if args.report:
        report = [
            {
                "name": name,
                "anchors": [
                    {"position": i, "column": certificate.placement.targets[i],
                     "worst_advantage": str(value), "kept": i in certificate.kept}
                    for i, value in sorted(certificate.regret.items())
                ],
            }
            for (name, _), certificate in zip(queries, certificates)
        ]
        args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    try:
        run()
    except ValueError as error:
        sys.exit(str(error))
