"""Row deletion for genotypes whose distinct heterozygous supports meet at most once."""

from argparse import ArgumentParser
from itertools import combinations
import json


def support(row):
    return sum(1 << i for i, allele in enumerate(row) if allele == "2")


def projection(row, sites):
    """Two forced projected haplotypes when at most one listed site is heterozygous."""
    first = second = 0
    for site in sites:
        first = 2 * first + (row[site] == "1")
        second = 2 * second + (row[site] != "0")
    return first, second


def geodesic(points, anchor):
    """Return a starting haplotype or owners of an incompatible subinstance."""
    if len(points) <= 1:
        return next(iter(points), 0), set()
    x, y = max(combinations(points, 2), key=lambda pair: (pair[0] ^ pair[1]).bit_count())
    interval = x ^ y
    for point in points:
        if (point ^ x) & ~interval:
            return None, {anchor, points[x], points[y], points[point]}
    order = sorted(points, key=lambda point: (x ^ point).bit_count())
    for a, b in zip(order, order[1:]):
        if (x ^ a) & ~(x ^ b):
            return None, {points[x], points[y], points[a], points[b]}
    return x, set()


def inspect(rows, masks, width):
    """Return resolved haplotypes or a nonempty row obstruction."""
    for i, j in combinations(range(width), 2):
        owners = {}
        for number, row in rows.items():
            if row[i] == row[j] == "2":
                continue
            for point in projection(row, (i, j)):
                owners[point] = number
            if len(owners) == 4:
                return None, set(owners.values())

    groups = {masks[number]: number for number in rows if masks[number].bit_count() >= 2}
    starts = {}
    for mask, anchor in groups.items():
        sites = [i for i in range(width) if mask & (1 << i)]
        owners = {}
        for number, row in rows.items():
            if masks[number] != mask:
                for point in projection(row, sites):
                    owners[point] = number
        start, obstruction = geodesic(owners, anchor)
        if obstruction:
            return None, obstruction
        starts[mask] = dict(zip(sites, format(start, f"0{len(sites)}b")))

    haplotypes = {}
    for number, row in rows.items():
        bits = starts.get(masks[number], {})
        a = "".join(bits.get(i, "0") if allele == "2" else allele for i, allele in enumerate(row))
        b = "".join(str(1 - int(a[i])) if allele == "2" else allele for i, allele in enumerate(row))
        haplotypes[number] = (a, b)
    return haplotypes, set()


def repair(matrix, budget, ancestor=None):
    """Return (deleted indices, haplotype pairs indexed by survivor), or None.

    Rows and the optional immutable ancestral haplotype are strings. Indices
    start at zero. A completely observed matrix is required.
    """
    if budget < 0:
        raise ValueError("the deletion budget must be nonnegative")
    width = len(matrix[0]) if matrix else len(ancestor or "")
    if any(len(row) != width or set(row) - set("012") for row in matrix):
        raise ValueError("expected equally long rows of 0, 1 and 2")
    if ancestor is not None and (len(ancestor) != width or set(ancestor) - set("01")):
        raise ValueError("expected a binary ancestor of the same width")
    rows = dict(enumerate(matrix))
    root = len(rows)
    if ancestor is not None:
        rows[root] = ancestor
    masks = {number: support(row) for number, row in rows.items()}
    if any((a & b).bit_count() > 1 for a, b in combinations(set(masks.values()), 2)):
        raise ValueError("unequal heterozygous supports share multiple sites")

    # Iterative depth-first search also permits budgets above Python's recursion limit.
    pending = [()]
    while pending:
        deleted = pending.pop()
        removed = set(deleted)
        current = {i: row for i, row in rows.items() if i not in removed}
        result, obstruction = inspect(current, masks, width)
        if result is not None:
            result.pop(root, None)
            return sorted(deleted), result
        if len(deleted) < budget:
            pending.extend(deleted + (i,) for i in sorted(obstruction - {root}, reverse=True))
    return None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("budget", type=int)
    parser.add_argument("rows", nargs="*")
    parser.add_argument("--ancestor")
    args = parser.parse_args()
    result = repair(args.rows, args.budget, args.ancestor)
    print(json.dumps(None if result is None else {"deleted": result[0], "haplotypes": result[1]}))
