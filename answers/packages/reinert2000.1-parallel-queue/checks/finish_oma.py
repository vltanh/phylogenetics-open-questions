"""Use a DCA/OMA FASTA alignment only as the incumbent for the parallel exact pass."""

import argparse
from pathlib import Path
import string
import struct
import subprocess
import sys


def fasta(path):
    records = []
    for line in path.read_text().splitlines():
        if line.startswith(">"):
            records.append((line[1:], []))
        elif line.strip():
            if not records:
                raise ValueError("expected a FASTA header")
            if not line.isascii():
                raise ValueError("FASTA sequence lines must contain only ASCII")
            records[-1][1].append("".join(line.split()).upper())
    return [(name, "".join(parts)) for name, parts in records]


def legacy_int(token):
    """The legacy reader scans scores as float and casts to its integer score type."""
    single_precision = struct.unpack("f", struct.pack("f", float(token)))[0]
    return int(single_precision)


def cost_file(path):
    items = path.read_text().split()
    if not items or (len(items) - 1) % 3:
        raise ValueError("expected the opening surcharge followed by 'symbol symbol score' triples")
    scores = {}
    valid_symbols = set("-" + string.ascii_uppercase)
    for a, b, raw_score in zip(items[1::3], items[2::3], items[3::3]):
        if not a.isascii() or not b.isascii() or a.upper() not in valid_symbols or b.upper() not in valid_symbols:
            raise ValueError(f"invalid score symbol in {a!r}, {b!r}")
        a, b = a.upper(), b.upper()
        scores[a, b] = scores[b, a] = legacy_int(raw_score)
    return legacy_int(items[0]), scores


def incumbent_masks(rows):
    if len({len(row) for row in rows}) != 1:
        raise ValueError("incumbent FASTA must have the same aligned column count for each row")
    return [sum(1 << row for row, letter in enumerate(column) if letter != "-")
            for column in zip(*rows) if any(letter != "-" for letter in column)]


def encode_problem(words, opening, matrix, weights):
    alphabet = "".join(sorted(set("".join(words)))) or "A"
    if not alphabet.isascii() or not alphabet.isalpha():
        raise ValueError("FASTA sequences must contain ASCII letters and optional '-' gaps")
    symbols = "-" + alphabet
    triangle_size = len(words) * (len(words) - 1) // 2
    if len(weights) != triangle_size:
        raise ValueError(f"expected {triangle_size} pair weights")
    return "\n".join([
        f"{len(words)} {opening} {alphabet}",
        *[" ".join(str(matrix.get((a, b), 0)) for b in symbols) for a in symbols],
        " ".join(word or "-" for word in words),
        " ".join(map(str, weights)),
        "",
    ])


def decode(words, columns):
    cursors = [iter(word) for word in words]
    rows = [[] for _ in words]
    for column in columns:
        for i, row in enumerate(rows):
            row.append(next(cursors[i]) if column & (1 << i) else "-")
    return ["".join(row) for row in rows]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=Path)
    parser.add_argument("workers", type=int)
    parser.add_argument("alignment", type=Path)
    parser.add_argument("cost_file", type=Path)
    parser.add_argument("--weights", type=Path, help="OMA numeric weight file in input-order pairs")
    args = parser.parse_args()

    try:
        records = fasta(args.alignment)
        if len(records) < 2:
            raise ValueError("expected at least two sequences")
        names, rows = zip(*records)
        words = [row.replace("-", "") for row in rows]
        opening, matrix = cost_file(args.cost_file)
        if args.weights is None:
            weights = [1] * (len(rows) * (len(rows) - 1) // 2)
        else:
            weights = [legacy_int(token) for token in args.weights.read_text().split()]
        problem = encode_problem(words, opening, matrix, weights)
        masks = " ".join(map(str, incumbent_masks(rows))) + "\n"
        process = subprocess.run([str(args.solver.resolve()), str(args.workers), "--stdin-incumbent"],
                                 input=problem + masks, capture_output=True, text=True, check=True)
        score, aligned, stats = process.stdout.splitlines()
        expanded, rounds, widest = stats.split()
        print(f"score {score}, expanded {expanded}, rounds {rounds}, widest {widest}", file=sys.stderr)
        for name, row in zip(names, decode(words, [int(x) for x in aligned.split()])):
            print(f">{name}\n{row}")
    except subprocess.CalledProcessError as error:
        parser.exit(1, error.stderr)
    except (OSError, OverflowError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
