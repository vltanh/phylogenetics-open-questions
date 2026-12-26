"""Exact no-rainbow coloring parameterized by the number of loci.

Each locus is a collection of integer taxon indices in range(n). A returned
coloring uses all q colors. None certifies that none exists. Optional lists
are q-bit masks. The implementation uses only Python's standard library.
"""

from itertools import product


def _normalize(n, loci, q, lists):
    if n < 0 or q < 1:
        raise ValueError("require n >= 0 and q >= 1")
    loci = tuple(tuple(sorted(set(s))) for s in loci)
    if any(x < 0 or x >= n for s in loci for x in s):
        raise ValueError("taxon index out of range")
    full = (1 << q) - 1
    lists = [full] * n if lists is None else list(lists)
    if len(lists) != n or any(a < 0 or a > full for a in lists):
        raise ValueError("lists must contain n masks of q colors")
    return loci, lists, full


def hall_defect(palettes, q):
    """Return a deficient color subset, or zero if every Hall test passes."""
    for subset in range(1, 1 << q):
        if sum(bool(a & subset) for a in palettes) < subset.bit_count():
            return subset
    return 0


def _representatives(palettes, q):
    """Match every color to a distinct allowed taxon, or return None."""
    owner = [-1] * len(palettes)

    def augment(color, seen):
        for x, mask in enumerate(palettes):
            if x in seen or not (mask & (1 << color)):
                continue
            seen.add(x)
            if owner[x] < 0 or augment(owner[x], seen):
                owner[x] = color
                return True
        return False

    for color in range(q):
        if not augment(color, set()):
            return None
    result = [(a & -a).bit_length() - 1 for a in palettes]
    for x, color in enumerate(owner):
        if color >= 0:
            result[x] = color
    return result


def solve(n, loci, q=4, lists=None, *, diagnostics=False):
    """Return a surjective no-rainbow coloring, or None.

    Runtime O(q**k * (L + n + q*q*n + k)), where L is incidence
    size. Working storage is polynomial in input size for fixed q.
    Diagnostics optionally record the number and kinds of rejected branches.
    """
    loci, lists, full = _normalize(n, loci, q, lists)
    counts = {"branches": 0, "empty_palette": 0, "matching_defect": 0}
    if n < q or any(a == 0 for a in lists):
        return (None, counts) if diagnostics else None
    for missing in product(range(q), repeat=len(loci)):
        counts["branches"] += 1
        palettes = lists.copy()
        for e, color in zip(loci, missing):
            keep = full ^ (1 << color)
            for x in e:
                palettes[x] &= keep
        if any(a == 0 for a in palettes):
            counts["empty_palette"] += 1
            continue
        result = _representatives(palettes, q)
        if result is None:
            counts["matching_defect"] += 1
            continue
        return (result, counts) if diagnostics else result
    return (None, counts) if diagnostics else None


def check_witness(n, loci, colors, q=4, lists=None):
    loci, lists, full = _normalize(n, loci, q, lists)
    return (
        colors is not None and len(colors) == n
        and set(colors) == set(range(q))
        and all(lists[x] & (1 << colors[x]) for x in range(n))
        and all(len({colors[x] for x in e}) < q for e in loci)
    )


if __name__ == "__main__":
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON with n, loci, optional q and lists")
    args = parser.parse_args()
    with open(args.input) as stream:
        data = json.load(stream)
    coloring, diagnostics = solve(**data, diagnostics=True)
    print(json.dumps({"feasible": coloring is not None,
                      "coloring": coloring, "diagnostics": diagnostics}, indent=2))
