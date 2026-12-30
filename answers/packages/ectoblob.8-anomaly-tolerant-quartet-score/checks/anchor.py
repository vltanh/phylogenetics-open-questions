#!/usr/bin/env python3
"""Construct an ECToBlob starting tree from the quartets of one reference taxon.

Each row is ordered ab|cd, ac|bd, ad|bc for the listed taxa.
In exact-line mode both losing entries must agree. Use this mode on
exact concordance factors satisfying the local identification conditions.
"""

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

from infer import transformed_table
from independent_graft import pairings


def winner(q, scores, reference, line=False):
    """Return the preferred pair away from the reference, if there is one."""
    i = scores.index(max(scores))
    other = [v for j, v in enumerate(scores) if j != i]
    if max(other) == scores[i] or (line and other[0] != other[1]):
        return None
    left, right = pairings(q)[i]
    return frozenset(right if reference in left else left)


def read_votes(weights, reference, line=False):
    return {q: winner(q, scores, reference, line) for q, scores in weights.items()
            if reference in q}


def certificates(pivot, reference, others, votes):
    """Enumerate all sets certified by this member using a win-count order."""
    won = {i: set() for i in others}
    for y, z in combinations(others, 2):
        key = tuple(sorted((pivot, reference, y, z)))
        pair = votes[key]
        if pair is not None and pivot in pair:
            if y in pair:
                won[y].add(z)
            else:
                won[z].add(y)
    order = sorted(others, key=lambda y: (-len(won[y]), y))
    prefix = set()
    crossings = 0
    yield frozenset([pivot])
    for y in order:
        # Add wins from y to unvisited taxa and remove earlier wins over y.
        crossings += len(won[y])
        for z in prefix:
            crossings -= (z in won[y]) + (y in won[z])
        prefix.add(y)
        if crossings == len(prefix) * (len(order) - len(prefix)):
            yield frozenset(prefix | {pivot})


def clusters(n, reference, votes):
    """Keep a set exactly when every member certifies it."""
    members = [i for i in range(n) if i != reference]
    tallies = Counter()
    for pivot in members:
        others = [i for i in members if i != pivot]
        tallies.update(certificates(pivot, reference, others, votes))
    return {part for part, votes_for in tallies.items() if votes_for == len(part)}


def children(parts):
    """The smallest strict superset is the parent of each nonroot cluster."""
    out = {part: [] for part in parts}
    for part in sorted(parts, key=lambda c: (len(c), sorted(c))):
        parent = min((other for other in parts if part < other), key=len, default=None)
        if parent is not None:
            out[parent].append(part)
    return out


def refine(parts):
    """Use a deterministic comb to resolve every multifurcation."""
    result = set(parts)
    for group in children(parts).values():
        while len(group) > 2:
            group.append(group.pop() | group.pop())
            result.add(group[-1])
    return result


def newick(parts, labels, reference):
    def quote(i):
        return "'" + str(labels[i]).replace("'", "''") + "'"

    sub = children(parts)
    output = {}
    for part in sorted(parts, key=len):
        if len(part) == 1:
            output[part] = quote(next(iter(part)))
        else:
            output[part] = "(" + ",".join(output[s] for s in sub[part]) + ")"
    top = max(parts, key=len)
    # Suppress the degree-two root of the hierarchy.
    return "(" + ",".join([quote(reference), *(output[s] for s in sub[top])]) + ");"


def infer(data, reference=0, line=False):
    labels, weights = transformed_table(data, "plugin", reference=reference)
    parts = clusters(len(labels), reference, read_votes(weights, reference, line))
    internal = sorted((sorted(p) for p in parts if 1 < len(p) < len(labels) - 1),
                      key=lambda p: (len(p), p))
    return {
        "reference": labels[reference],
        "mode": "exact line" if line else "centered square",
        "tree": newick(parts, labels, reference),
        "binary_refinement": newick(refine(parts), labels, reference),
        "internal_sides_away_from_reference": [[labels[i] for i in p] for p in internal],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--root-index", type=int, default=0,
                        help="Index of the reference leaf, starting at zero")
    parser.add_argument("--line", action="store_true",
                        help="Require equality of the losing entries for exact CF inputs")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    print(json.dumps(infer(data, args.root_index, args.line), indent=2))


if __name__ == "__main__":
    main()
