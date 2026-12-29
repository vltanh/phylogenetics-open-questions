"""Exact deletion and phasing for finite ternary matrices, using row obstructions."""
from itertools import combinations, product


def phases(row):
    """Each unordered resolution once, with the first heterozygous site set to zero."""
    sites = [index for index, value in enumerate(row) if value == 2]
    for tail in product((0, 1), repeat=max(0, len(sites) - 1)):
        first = list(row)
        for index, value in zip(sites, (0, *tail)):
            first[index] = value
        second = [1 - a if g == 2 else a for a, g in zip(first, row)]
        yield tuple(first), tuple(second)


def scan(rows, kept, prescribed, rooted, width):
    """Return conflict owners or a resolution, for a fixed choice on the wide rows."""
    missing = {}
    for a, b in combinations(range(width), 2):
        owner = {(0, 0): None} if rooted else {}
        for r in kept:
            row = rows[r]
            if r in prescribed:
                pairs = [(h[a], h[b]) for h in prescribed[r]]
            elif row[a] == row[b] == 2:
                continue
            else:
                left = (0, 1) if row[a] == 2 else (row[a],)
                right = (0, 1) if row[b] == 2 else (row[b],)
                pairs = product(left, right)
            for gamete in pairs:
                owner.setdefault(gamete, r)
            if len(owner) == 4:
                return set(owner.values()) - {None}, None
        missing[a, b] = next(g for g in product((0, 1), repeat=2) if g not in owner)
    resolution = {}
    for r in kept:
        if r in prescribed:
            resolution[r] = prescribed[r]
            continue
        row = rows[r]
        sites = [j for j, value in enumerate(row) if value == 2]
        candidates = phases(row)
        if len(sites) == 2:
            a, b = sites
            forbidden = missing[a, b]
            resolution[r] = next(pair for pair in candidates
                                 if all((h[a], h[b]) != forbidden for h in pair))
        else:
            resolution[r] = next(candidates)
    return set(), resolution


def repair(rows, k, rooted=True):
    """Return (deleted indices, haplotype pairs keyed by retained index), or None."""
    rows = tuple(tuple(row) for row in rows)
    width = len(rows[0]) if rows else 0
    if k < 0 or any(len(row) != width or any(g not in (0, 1, 2) for g in row)
                    for row in rows):
        raise ValueError("expected rectangular ternary rows and a nonnegative budget")
    all_rows = frozenset(range(len(rows)))
    wide = [r for r in all_rows if rows[r].count(2) > 2]
    prescribed = {}

    def branch(kept, budget):
        conflict, witness = scan(rows, kept, prescribed, rooted, width)
        if witness is not None:
            return all_rows - kept, witness
        if budget:
            for r in sorted(conflict):
                solution = branch(kept - {r}, budget - 1)
                if solution is not None:
                    return solution
        return None

    def assign(index):
        if index == len(wide):
            return branch(all_rows, k)
        r = wide[index]
        for prescribed[r] in phases(rows[r]):
            solution = assign(index + 1)
            if solution is not None:
                return solution
        del prescribed[r]
        return None

    return assign(0)
