"""MPPH feasibility and rank certificates in the unrooted four-gamete model.

The GF(2) feasibility backend uses the two-column phase equations also used
in catalogue PR #451. This standard library version is polynomial.
"""

from collections import deque
from fractions import Fraction
from itertools import combinations, product


def gf2_basis(masks):
    pivots = {}
    for mask in masks:
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = mask
                break
            mask ^= pivots[pivot]
    return pivots


def rational_rank(matrix):
    pivots = {}
    for raw in matrix:
        row = [Fraction(value) for value in raw]
        for column in range(len(row)):
            value = row[column]
            if value == 0:
                continue
            if column not in pivots:
                pivots[column] = [entry / value for entry in row]
                break
            row = [entry - value * other for entry, other in zip(row, pivots[column])]
    return len(pivots)


def binary_mask(row):
    return sum(1 << j for j, value in enumerate(row) if value == 2)


def solve_equations(equations):
    pivots = {}
    for mask, rhs in equations:
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = (mask, rhs)
                break
            other, value = pivots[pivot]
            mask ^= other
            rhs ^= value
        if not mask and rhs:
            return None
    solution = 0
    for pivot, (mask, rhs) in sorted(pivots.items()):
        if (mask & solution).bit_count() % 2 != rhs:
            solution |= 1 << pivot
    return solution


def phase_solution(rows):
    """Give one normalized pair per row, or None for infeasibility."""
    width = len(rows[0]) if rows else 0
    var = {}
    for i, row in enumerate(rows):
        for j, value in enumerate(row):
            if value == 2:
                var[i, j] = 1 << len(var)
    equations = []
    for i, row in enumerate(rows):
        anchor = next((j for j, value in enumerate(row) if value == 2), None)
        if anchor is not None:
            equations.append((var[i, anchor], 0))
    for j, k in combinations(range(width), 2):
        background = set()
        owner_masks = []
        for i, row in enumerate(rows):
            x, y = row[j], row[k]
            if x == y == 2:
                owner_masks.append(var[i, j] ^ var[i, k])
            else:
                background.update(product((0, 1) if x == 2 else (x,),
                                          (0, 1) if y == 2 else (y,)))
        if len(background) == 4:
            return None
        if owner_masks:
            reference = owner_masks[0]
            equations.extend((reference ^ other, 0) for other in owner_masks[1:])
            if {(0, 0), (1, 1)} <= background:
                equations.append((reference, 0))
            elif {(0, 1), (1, 0)} <= background:
                equations.append((reference, 1))
    solution = solve_equations(equations)
    if solution is None:
        return None
    pairs = []
    for i, row in enumerate(rows):
        first = tuple(int(bool(solution & var[i, j])) if value == 2 else value
                      for j, value in enumerate(row))
        second = tuple(1 - first[j] if value == 2 else value for j, value in enumerate(row))
        pairs.append((first, second))
    return pairs


def endpoint_graph(pairs):
    adjacency = {}
    for a, b in pairs:
        adjacency.setdefault(a, set()).add(b)
        adjacency.setdefault(b, set()).add(a)
    return adjacency


def alternative_distance(adjacency, source, target):
    """Distance from source to target after deleting their edge."""
    prev = {source}
    queue = deque([(source, 0)])
    while queue:
        here, hops = queue.popleft()
        for nxt in adjacency[here]:
            if here == source and nxt == target:
                continue
            if nxt == target:
                return hops + 1
            if nxt not in prev:
                prev.add(nxt)
                queue.append((nxt, hops + 1))
    return None


def certificate(rows, pairs):
    """The caller supplies a deduplicated matrix and one feasible pair per row."""
    real = rational_rank([[1 if x == 2 else 2 * x for x in row] + [2] for row in rows])
    masks = list(map(binary_mask, rows))
    binary = len(gf2_basis(masks))
    coloops = sum(mask != 0 and len(gf2_basis(masks[:i] + masks[i + 1:])) < binary
                  for i, mask in enumerate(masks))
    forced = masks.count(0)
    adjacency = endpoint_graph(pairs)
    lengths = [d + 1 for a, b in pairs if a != b
               if (d := alternative_distance(adjacency, a, b)) is not None]
    girth = min(lengths, default=None)
    # Even cycles are at least four and have length at least the ordinary girth.
    even_lower = max(4, 2 * ((girth + 1) // 2)) if girth is not None else 4
    upper = min(real + binary, 2 * real - forced,
                real + (real + (even_lower - 2) * coloops - forced) // (even_lower - 1))
    if girth is None:
        upper = min(upper, real + coloops)
    return {
        "rational_rank": real,
        "binary_rank": binary,
        "coloops": coloops,
        "homozygous_rows": forced,
        "girth": girth,
        "rank_upper_bound": upper,
        "lower_bound": max(real, binary + int(bool(rows)), forced),
        "size": len(adjacency),
    }


def approximate(matrix):
    rows = list(dict.fromkeys(tuple(row) for row in matrix))
    width = len(rows[0]) if rows else 0
    if any(len(row) != width or any(x not in (0, 1, 2) for x in row) for row in rows):
        raise ValueError("expected a rectangular matrix with entries in 0, 1, 2")
    pairs = phase_solution(rows)
    if pairs is None:
        return None
    return {
        "haplotypes": sorted(endpoint_graph(pairs)),
        **certificate(rows, pairs),
    }
