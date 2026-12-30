"""Enumerate legal minimal separators of a partial character matrix."""

import argparse
from itertools import product
import json
from pathlib import Path


def incidence(rows):
    """Return the observed vertices of each row and their inverse lists."""
    if not rows or not rows[0] or any(len(row) != len(rows[0]) for row in rows):
        raise ValueError("Supply a nonempty rectangular matrix")
    vertices = {}
    row_states = []
    for r, row in enumerate(rows):
        seen = []
        for c, b in enumerate(row):
            if b is None:
                continue
            if type(b) is not int or b < 0:
                raise ValueError("Entries must be nonnegative integers or null")
            v = (c, b)
            vertices.setdefault(v, []).append(r)
            seen.append(v)
        row_states.append(seen)
    return row_states, vertices


def full_test(row_states, vertices, cut):
    """Traverse surviving states through shared taxon rows."""
    unseen = set(vertices) - cut
    visited_rows = set()
    full = False
    while unseen:
        boundary = set()
        stack = [unseen.pop()]
        while stack:
            for r in vertices[stack.pop()]:
                if r in visited_rows:
                    continue
                visited_rows.add(r)
                for u in row_states[r]:
                    if u in cut:
                        boundary.add(u)
                    elif u in unseen:
                        unseen.remove(u)
                        stack.append(u)
        if len(boundary) == len(cut):
            if full:
                return True
            full = True
    return False


def blocks(rows, c):
    """Group equal observed entries and give each missing row a distinct block."""
    names = {}
    labels = []
    for r, row in enumerate(rows):
        key = row[c] if row[c] is not None else ("missing", r)
        labels.append(names.setdefault(key, len(names)))
    return len(names), labels


def separators(rows, max_size=None):
    """Return each qualifying separator of size below the number of columns."""
    row_states, vertices = incidence(rows)
    m = len(rows[0])
    if max_size is None:
        max_size = m-1
    if type(max_size) is not int or not 0 <= max_size < m:
        raise ValueError("The maximum size must lie between zero and m-1")
    choices = [blocks(rows, c) for c in range(m)]
    choices.sort(key=lambda pair: pair[0])
    result = set()
    for count, labels in choices[:max_size+1]:
        for bits in product((0, 1), repeat=count):
            first, second = set(), set()
            for r, states in enumerate(row_states):
                (first if bits[labels[r]] else second).update(states)
            cut = frozenset(first & second)
            if len(cut) > max_size or len({c for c, _ in cut}) != len(cut):
                continue
            if cut not in result and full_test(row_states, vertices, cut):
                result.add(cut)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON matrix with null for missing entries")
    parser.add_argument("--max-size", type=int, help="inclusive cutoff below the number of columns")
    args = parser.parse_args()
    cuts = separators(json.loads(args.input.read_text()), args.max_size)
    print(json.dumps(sorted(sorted(s) for s in cuts), indent=2))
