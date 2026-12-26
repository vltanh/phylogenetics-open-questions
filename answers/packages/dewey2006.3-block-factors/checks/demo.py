"""Read an interaction graph and compute a projected alignment hull with witnesses."""

import argparse
from fractions import Fraction
import json
from pathlib import Path

from polytope import BlockOracle, Scoring, planar_hull


def aligned_strings(names, sequences, columns):
    table = {name: [] for name in names}
    for column in columns:
        residues = dict(column)
        for i, name in enumerate(names):
            table[name].append(sequences[i][residues[i]] if i in residues else "-")
    return {name: "".join(row) for name, row in table.items()}


def parse_input(data):
    names = tuple(data["sequences"])
    sequences = tuple(data["sequences"].values())
    if any(not isinstance(row, str) or "-" in row for row in sequences):
        raise ValueError("input rows must be ungapped strings")
    counts = {}
    for a, b, weight in data["pairs"]:
        pair = tuple(sorted((names.index(a), names.index(b))))
        if pair in counts:
            raise ValueError("duplicate scored pair")
        counts[pair] = Fraction(weight)
    scoring = Scoring()
    if "substitutions" in data:
        replacements = {}
        for a, b, features in data["substitutions"]:
            key = tuple(sorted((a, b)))
            if key in replacements:
                raise ValueError("duplicate substitution pair")
            replacements[key] = tuple(map(Fraction, features))
        scoring = Scoring(substitutions=replacements)
    return names, sequences, BlockOracle(sequences, counts, scoring)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    names, sequences, oracle = parse_input(data)
    result, queries = planar_hull(oracle, data["axes"])
    print(json.dumps({
        "blocks": [[(names[u], names[v]) for u, v in block] for block in oracle.blocks],
        "oracle_queries": queries,
        "vertices": [{"point": tuple(map(str, coords)), "rows": aligned_strings(names, sequences, aln)}
                     for coords, aln in result],
    }, indent=2))


if __name__ == "__main__":
    main()
