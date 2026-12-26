"""Minimum Genotype Removal with a site meeting all repeated support pairs."""

from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations
import json

from signed import delete


def support(row):
    return frozenset(i for i, a in enumerate(row) if a == "2")


def pivot(supports, width):
    choices = set(range(width))
    for a, b in combinations(set(supports), 2):
        common = a & b
        if len(common) > 2:
            return None
        if len(common) == 2:
            choices.intersection_update(common)
    return min(choices, default=None)


def resolve(rows, keep, width, fixed=None):
    """Binary elimination for the four-gamete test with an optional shared phase."""
    pivots = {}

    def equation(mask):
        while mask > 1:
            bit = mask.bit_length()-1
            if bit not in pivots:
                pivots[bit] = mask
                return True
            mask ^= pivots[bit]
        return not mask

    def at(r, j):
        return 1 << (1+r*width+j)

    for number, (x, y) in enumerate(combinations(range(width), 2)):
        d = 1 << (1+width*len(rows)+number)
        forced = set()
        for i in keep:
            a, b = rows[i][x], rows[i][y]
            if a == b == "2":
                if not equation(at(i, x) ^ at(i, y) ^ d):
                    return None
                if fixed and {x, y} == set(fixed[:2]) and not equation(d ^ fixed[2]):
                    return None
            else:
                forced.update((int(u), int(v)) for u in ("01" if a == "2" else a)
                              for v in ("01" if b == "2" else b))
        for bit in (0, 1):
            if (0, bit) in forced and (1, 1-bit) in forced and not equation(d ^ bit):
                return None
    bits = 1
    for i in sorted(pivots):
        if (bits & pivots[i]).bit_count() % 2:
            bits |= 1 << i
    phases = {}
    for i in keep:
        left = "".join(str(int(bool(at(i, j) & bits))) if x == "2" else x
                       for j, x in enumerate(rows[i]))
        right = "".join(str(1-int(u)) if x == "2" else u for x, u in zip(rows[i], left))
        phases[i] = left, right
    return phases


def network(rows, masks, keep, z, width):
    blocks = defaultdict(set)
    for i in keep:
        if z in masks[i]:
            blocks[masks[i]-{z}].add(i)
    star = set().union(*blocks.values())
    sites = set().union(*blocks)
    background = {x: next(rows[i][x] for i in star if x not in masks[i]) for x in sites}
    shared = {x for x in sites if sum(x in petal for petal in blocks) >= 2}
    ref = len(rows)+width
    projected = {}
    for r in keep-star:
        b = int(rows[r][z])
        projected[r] = {x for x in sites if rows[r][x] != background[x]}
        if projected[r]:
            yield ref, r, b
            for x in projected[r]:
                yield r, len(rows)+x, 0
    for petal, group in blocks.items():
        ports = sorted(petal & shared)
        assert len(ports) <= 2
        for i in group:
            if len(ports) == 2:
                yield i, len(rows)+ports[0], 0
                yield i, len(rows)+ports[1], 1
            elif ports:
                x = ports[0]
                yield i, len(rows)+x, 1
                for r, touch in projected.items():
                    if touch & (petal-{x}) and rows[r][x] != str(1-int(background[x])):
                        yield i, r, 0


def repair(matrix, budget, ancestor=None):
    """Find deleted row indices and surviving haplotypes or report infeasibility."""
    if not isinstance(budget, int) or budget < 0:
        raise ValueError("expected a nonnegative integer budget")
    width = len(matrix[0]) if matrix else len(ancestor or "")
    if any(len(row) != width or set(row)-set("012") for row in matrix):
        raise ValueError("expected a rectangular ternary matrix")
    if ancestor is not None and (len(ancestor) != width or set(ancestor)-set("01")):
        raise ValueError("expected a binary ancestor of the same width")
    rows = list(matrix) + ([] if ancestor is None else [ancestor])
    masks = list(map(support, rows))
    z = pivot(masks, width)
    if z is None and width:
        raise ValueError("no common pivot for the repeated site pairs")
    individuals = set(range(len(matrix)))
    all_rows = frozenset(range(len(rows)))
    remaining = min(len(individuals), budget)

    def search(start, fixed):
        pending = [frozenset(start)]
        while pending:
            keep = pending.pop()
            left = remaining - len(all_rows-keep)
            if left < 0:
                continue
            answer = resolve(rows, keep, width, fixed)
            if answer is None and left:
                active = keep & individuals
                core = next((part for part in combinations(sorted(active), min(4, len(active)))
                             if resolve(rows, set(part) | (all_rows-individuals), width, fixed)
                             is None), None)
                if core is not None:
                    pending.extend(keep-{i} for i in core)
                    continue
                if fixed:
                    raise AssertionError("missing shared-pair certificate")
                petals = [masks[i]-{z} for i in keep if z in masks[i]]
                if not petals or set.intersection(*map(set, petals)):
                    continue
                cut = delete(network(rows, masks, keep, z, width), active, left)
                if cut is None:
                    continue
                keep -= cut
                answer = resolve(rows, keep, width)
                assert answer is not None
            if answer is not None:
                answer.pop(len(matrix), None)
                return sorted(all_rows-keep), answer
        return None

    direct = search(all_rows, None)
    if direct is not None or not remaining:
        return direct
    for x in range(width):
        if x == z:
            continue
        start = {i for i, h in enumerate(masks) if z not in h or x in h}
        if len(rows)-len(start) > remaining:
            continue
        for phase in (0, 1):
            answer = search(start, (z, x, phase))
            if answer is not None:
                return answer
    return None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("budget", type=int)
    parser.add_argument("rows", nargs="*")
    parser.add_argument("--ancestor")
    args = parser.parse_args()
    result = repair(args.rows, args.budget, args.ancestor)
    print(json.dumps(None if result is None else {"deleted": result[0], "haplotypes": result[1]}))
