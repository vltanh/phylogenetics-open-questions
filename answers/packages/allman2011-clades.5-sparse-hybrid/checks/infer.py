"""Infer a hierarchy from a sparse table of exact clade frequencies."""

from __future__ import annotations

import argparse
import json
from collections import defaultdict
from fractions import Fraction
from math import isqrt
from pathlib import Path


def compatible(a: int, b: int) -> bool:
    c = a & b
    return c == 0 or c == a or c == b


def bits(mask: int):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def tree_clades(tree, positions):
    found = set()
    values = []
    pending = [(tree, False)]
    while pending:
        node, combine = pending.pop()
        if combine:
            b, a = values.pop(), values.pop()
            if a & b:
                raise ValueError("duplicate leaf in tree")
            found.add(a | b)
            values.append(a | b)
        elif isinstance(node, str):
            if node not in positions:
                raise ValueError(f"unknown leaf {node!r}")
            values.append(1 << positions[node])
        elif isinstance(node, list) and len(node) == 2:
            pending.extend([(node, True), (node[1], False), (node[0], False)])
        else:
            raise ValueError("each internal node must have exactly two children")
    (root,) = values
    if root != (1 << len(positions)) - 1:
        raise ValueError("every gene tree must contain every taxon")
    found.discard(root)
    return found


def summarize(taxa, trees):
    if len(set(taxa)) != len(taxa) or len(taxa) < 3:
        raise ValueError("at least three distinct taxa required")
    if not trees:
        raise ValueError("at least one tree required")
    positions = {s: i for i, s in enumerate(taxa)}
    counts = defaultdict(int)
    for tree in trees:
        for c in tree_clades(tree, positions):
            counts[c] += 1
    return {c: Fraction(v, len(trees)) for c, v in counts.items()}


def invariant_range(freq, candidate):
    """Maximum range across nonempty outside keys.

    Missing candidate coordinates have value zero. Empty outside fibres are
    excluded. Zero-frequency clades are removed before calling this function.
    """
    cells = defaultdict(lambda: defaultdict(Fraction))
    additions = 0
    for clade, weight in freq.items():
        outside = clade & ~candidate
        if not outside:
            continue
        inside = clade & candidate
        # Clades with no candidate taxon contribute a zero vector.
        if not inside:
            continue
        for bit in bits(inside):
            cells[outside][bit] += weight
            additions += 1
    maximum = Fraction(0)
    witness = None
    coords = list(bits(candidate))
    for outside, cell in cells.items():
        lo = min(coords, key=lambda bit: (cell.get(bit, 0), bit))
        hi = max(coords, key=lambda bit: (cell.get(bit, 0), -bit))
        score = cell.get(hi, 0) - cell.get(lo, 0)
        if score > maximum:
            maximum = score
            witness = (outside, hi, lo)
    return maximum, witness, additions, len(cells)


def infer(freq, n, tolerance):
    tau = Fraction(tolerance)
    if tau < 0:
        raise ValueError("tolerance must be nonnegative")
    full = (1 << n) - 1
    clean = {}
    for clade, raw in freq.items():
        p = Fraction(raw)
        if clade <= 0 or clade & ~full or not 2 <= clade.bit_count() < n:
            raise ValueError("frequency table contains a non-proper or trivial clade")
        if not 0 <= p <= 1:
            raise ValueError("clade frequencies must lie in [0,1]")
        if p:
            clean[clade] = p
    anchors = {c for c, p in clean.items() if p > Fraction(1, 3) + tau}
    low = set()
    scores = {}
    additions = bucket_count = 0
    for candidate in sorted(clean):
        if candidate in anchors:
            continue
        if any(not compatible(candidate, a) for a in anchors):
            scores[candidate] = {"reason": "conflicts with an anchor"}
            continue
        score, witness, count, buckets = invariant_range(clean, candidate)
        additions += count
        bucket_count += buckets
        scores[candidate] = {"score": str(score), "witness": witness}
        if score <= tau:
            low.add(candidate)
    preliminary = anchors | low
    answer = {a for a in preliminary if all(compatible(a, b) for b in preliminary)}
    return {
        "clades": sorted(answer),
        "anchors": sorted(anchors),
        "discarded_conflicts": sorted(preliminary - answer),
        "scores": scores,
        "positive_clades": len(clean),
        "coordinate_additions": additions,
        "nonzero_buckets": bucket_count,
        "tolerance": str(tau),
    }


def hierarchy_newick(clades, taxa):
    n = len(taxa)
    full = (1 << n) - 1
    family = set(clades) | {full} | {1 << i for i in range(n)}
    if not all(compatible(a, b) for a in family for b in family):
        raise ValueError("output is not a hierarchy")

    def quote(s):
        return "'" + s.replace("'", "''") + "'"

    ordered = sorted(family, key=lambda c: (c.bit_count(), c))
    children = defaultdict(list)
    for j, a in enumerate(ordered[:-1]):
        parent = next(b for b in ordered[j + 1 :] if b & a == a)
        children[parent].append(a)
    pieces = []
    stack = [full]
    while stack:
        node = stack.pop()
        if isinstance(node, str):
            pieces.append(node)
        elif node.bit_count() == 1:
            pieces.append(quote(taxa[node.bit_length() - 1]))
        else:
            pieces.append("(")
            stack.append(")")
            first = True
            for child in sorted(children[node], reverse=True):
                if not first:
                    stack.append(",")
                stack.append(child)
                first = False
    return "".join(pieces) + ";"


def cutoff(m):
    """Rational tolerance for independent gene trees."""
    if m < 1:
        raise ValueError("positive locus count required")
    return Fraction(1, isqrt(isqrt(m)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument(
        "--tolerance",
        help="rational threshold such as 1/100, required for a frequency table",
    )
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text(), parse_float=Fraction)
    taxa = data["taxa"]
    if (
        len(set(taxa)) != len(taxa)
        or len(taxa) < 3
        or not all(isinstance(x, str) for x in taxa)
    ):
        raise ValueError("taxa must be a list of at least three distinct strings")
    if ("trees" in data) == ("frequencies" in data):
        parser.error("supply either trees or frequencies")
    tolerance = args.tolerance
    if "trees" in data:
        freq = summarize(taxa, data["trees"])
        if tolerance is None:
            tolerance = cutoff(len(data["trees"]))
    else:
        if tolerance is None:
            parser.error("supply --tolerance for a frequency table")
        pos = {s: i for i, s in enumerate(taxa)}
        freq = {}
        for row in data["frequencies"]:
            if len(row["clade"]) != len(set(row["clade"])):
                raise ValueError("duplicate taxon in a clade")
            mask = sum(1 << pos[s] for s in row["clade"])
            if mask in freq:
                raise ValueError("duplicate clade row")
            freq[mask] = Fraction(row["frequency"])
    result = infer(freq, len(taxa), tolerance)
    result["newick"] = hierarchy_newick(result["clades"], taxa)
    result["clade_labels"] = [
        [taxa[i] for i in range(len(taxa)) if c & (1 << i)] for c in result["clades"]
    ]
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
