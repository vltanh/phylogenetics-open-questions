#!/usr/bin/env python3
"""Exact balanced-transversion counts for a rooted binary Newick tree.

No dependencies. Labels and branch lengths do not affect the count.
The default count fixes the supplied root. --scope weak counts the intersection
over every root edge. Partial for the catalogue while Fu–Li conventions remain unverified.
"""
from __future__ import annotations

import argparse
import json
import math
import re
import sys
from dataclasses import dataclass

# State order: z, zy, zr, ze, zey, zer, za, e, r, y, f.
PACKET_NAMES = ('z', 'zy', 'zr', 'ze', 'zey', 'zer', 'za', 'e', 'r', 'y', 'f')
PACKET_KINDS_MASKS = ((0, 1), (0, 9), (0, 5), (0, 3), (0, 11), (0, 7), (0, 31), (1, 1), (2, 9), (3, 5), (4, 1))
PACKET_TABLE = (
    (6, 6, 6, 6, 6, 6, 6, 0, 1, 2, 0),
    (6, 6, 6, 6, 6, 6, 6, 1, 1, 5, 0),
    (6, 6, 6, 6, 6, 6, 6, 2, 4, 2, 0),
    (6, 6, 6, 6, 6, 6, 6, 3, 1, 2, 0),
    (6, 6, 6, 6, 6, 6, 6, 4, 1, 5, 0),
    (6, 6, 6, 6, 6, 6, 6, 5, 4, 2, 0),
    (6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6),
    (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (1, 1, 4, 1, 1, 4, 6, 8, 10, 3, 10),
    (2, 5, 2, 2, 5, 2, 6, 9, 3, 10, 10),
    (0, 0, 0, 0, 0, 0, 6, 10, 10, 10, 10),
)
LEAF_PACKETS = (0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1)


@dataclass(frozen=True)
class Summary:
    leaves: int
    survivors: int
    caterpillar: bool
    merges: int
    packets: tuple[int, ...] = LEAF_PACKETS

    @property
    def dimension(self):
        return 4**self.leaves-self.survivors

    @property
    def weak_dimension(self):
        return sum(self.packets[q] for q in (3, 4, 5, 6))


def join(left: Summary, right: Summary) -> Summary:
    a, b = left.leaves, right.leaves
    counts = [0]*11
    for i, x in enumerate(left.packets):
        if not x:
            continue
        for j, y in enumerate(right.packets):
            if y:
                counts[PACKET_TABLE[i][j]] += x*y
    return Summary(a+b, left.survivors*right.survivors-2*a*b,
                   (a == 1 or b == 1) and left.caterpillar and right.caterpillar,
                   1+left.merges+right.merges, tuple(counts))


TOKEN = re.compile(r"\s*(?:('(?:[^']|'')*')|([^\s(),;:']+)|([(),;:]))")


def tokenize(text):
    pos = 0
    while pos < len(text):
        match = TOKEN.match(text, pos)
        if match is None:
            if not text[pos:].strip():
                return
            raise ValueError(f"Invalid Newick token at character {pos}.")
        pos = match.end()
        yield next(v for v in match.groups() if v is not None)


def count_newick(text: str) -> Summary:
    """Streaming parser: O(height) summary records, no recursive Python calls."""
    frames = []
    root = None
    expecting_child = True
    internal_label = False
    length_next = False
    length_seen = False
    ended = False

    def attach(value):
        nonlocal root
        if frames:
            if len(frames[-1]) >= 2:
                raise ValueError("Every internal node must have exactly two children.")
            frames[-1].append(value)
        elif root is None:
            root = value
        else:
            raise ValueError("Only one rooted tree is allowed.")

    for token in tokenize(text):
        if ended:
            raise ValueError("Unexpected content after the final semicolon.")
        if length_next:
            try:
                value = float(token)
            except ValueError as err:
                raise ValueError("Expected a numeric branch length.") from err
            if not math.isfinite(value) or value < 0:
                raise ValueError("Branch lengths must be finite and nonnegative.")
            length_next = False
            continue
        if token == "(":
            if not expecting_child:
                raise ValueError("Missing comma before a subtree.")
            frames.append([])
            internal_label = False
        elif token == ",":
            if expecting_child or not frames or len(frames[-1]) != 1:
                raise ValueError("Each fork requires exactly two children.")
            expecting_child = True
            internal_label = False
            length_seen = False
        elif token == ")":
            if expecting_child or not frames or len(frames[-1]) != 2:
                raise ValueError("Each fork requires exactly two children.")
            left, right = frames.pop()
            attach(join(left, right))
            expecting_child = False
            internal_label = True
            length_seen = False
        elif token == ":":
            if expecting_child or length_seen:
                raise ValueError("Unexpected branch length.")
            length_next = True
            length_seen = True
            internal_label = False
        elif token == ";":
            if expecting_child or frames or root is None:
                raise ValueError("The rooted tree is incomplete.")
            ended = True
        elif expecting_child:
            attach(Summary(1, 4, True, 0))
            expecting_child = False
            internal_label = False
            length_seen = False
        elif internal_label:
            internal_label = False
        else:
            raise ValueError("Unexpected label; a comma or closing parenthesis is required.")
    if length_next or expecting_child or frames or root is None:
        raise ValueError("The rooted tree is incomplete.")
    return root


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("newick", nargs="?", help="Rooted binary Newick string; omit to read stdin.")
    parser.add_argument("--scope", choices=("rooted", "weak"), default="rooted",
                        help="rooted dimension (default), or the intersection over all root edges")
    args = parser.parse_args()
    try:
        result = count_newick(args.newick if args.newick is not None else sys.stdin.read())
    except ValueError as err:
        parser.error(str(err))
    # Counts have approximately 0.603*n decimal digits. Preserve exact output
    # beyond Python 3.11+'s default limit on integer-to-decimal conversion.
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    print(json.dumps({"status": "Partial for fu1992-construction.1; exact stated model count",
                      "scope": ("rooted" if args.scope == "rooted" else "all-edge-rootings weak intersection")+
                               " balanced-transversion homogeneous linear invariants",
                      "leaves": result.leaves,
                      "survivors": (result.survivors if args.scope == "rooted" else
                                    4**result.leaves-result.weak_dimension),
                      "invariant_dimension": (result.dimension if args.scope == "rooted" else result.weak_dimension),
                      "rooted_caterpillar": result.caterpillar,
                      "merges": result.merges}, indent=2))


if __name__ == "__main__":
    main()
