#!/usr/bin/env python3
"""Exact QS-Net full splits with at least three taxa on each side.

A positive 3|4 table supplies the larger split weights through the
dyadic recurrence. Missing keys mean zero. The units of the input
table are preserved. The CLI normalizes site counts at output.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import combinations, product
import json

from sparse_septets import alignment_sextets, key, sparse_septets


def septet_key(triple, quadruple):
    t, d = tuple(sorted(triple)), tuple(sorted(quadruple))
    if len(t) != 3 or len(d) != 4 or len(set(t + d)) != 7:
        raise ValueError("a septet needs a triple and a disjoint quadruple")
    return t, d


def right_minimum(triple, other, table):
    """Minimum F(T,D) over quadruples D in E."""
    if len(other) < 4:
        raise ValueError("the larger side must contain at least four taxa")
    best = None
    t = tuple(sorted(triple))
    for d in combinations(sorted(other), 4):
        value = table.get((t, d), 0)
        if value == 0:
            return 0
        if best is None or value < best:
            best = value
    return best


def four_by_four(left, right, table):
    """The eight differences of QS-Net equation (3), exactly."""
    if len(left) != 4 or len(right) != 4 or set(left) & set(right):
        raise ValueError("two disjoint quadruples required")
    best = None
    for a, b in ((tuple(left), tuple(right)), (tuple(right), tuple(left))):
        for x in a:
            t = tuple(sorted(y for y in a if y != x))
            value = table.get((t, tuple(sorted(b))), 0)
            value -= right_minimum(t, b + (x,), table)
            if value <= 0:
                return 0
            if best is None or value < best:
                best = value
    return best


def balanced_weight(left, right, table):
    """Minimum over all 4|4 restrictions, as in source equation (4)."""
    if min(len(left), len(right)) < 4 or set(left) & set(right):
        raise ValueError("disjoint sides of size at least four required")
    best = None
    for a in combinations(sorted(left), 4):
        for b in combinations(sorted(right), 4):
            value = four_by_four(a, b, table)
            if value == 0:
                return 0
            if best is None or value < best:
                best = value
    return best


def decode_side(taxa, triple, quadruple, table):
    """Recover the triple's full side from one candidate certificate.

    Exactness is guaranteed when the quadruple minimizes F(triple,D)
    within the opposite side of a positive balanced full split.
    Arbitrary certificates can produce false candidates. Verify them.
    """
    taxa = tuple(taxa)
    t, d = septet_key(triple, quadruple)
    threshold = table.get((t, d), 0)
    left = set(t)
    for x in taxa:
        if x not in left and x not in d:
            if right_minimum(t, d + (x,), table) < threshold:
                left.add(x)
    return tuple(x for x in taxa if x in left)


def block_children(n, width, cells):
    """Return each child once. Cell indices are increasing and zero based."""
    for i in range(len(cells)):
        if len(cells) > 1:
            yield width, cells[:i] + cells[i + 1:]
    if width > 1:
        half = width // 2
        choices = []
        for j in cells:
            a = 2 * j
            options = [(a,)]
            if (a + 1) * half < n:
                options.extend([(a + 1,), (a, a + 1)])
            choices.append(options)
        for parts in product(*choices):
            if sum(map(len, parts)) <= 8:
                yield half, tuple(x for part in parts for x in part)


def window(taxa, width, cells):
    return tuple(taxa[i] for j in cells
                 for i in range(j * width, min((j + 1) * width, len(taxa))))


def candidates(taxa, table):
    """Decode using a triple from a fixed five-taxon seed."""
    for t in combinations(taxa[:5], 3):
        rest = tuple(x for x in taxa if x not in t)
        for d in combinations(rest, 4):
            if table.get((t, d), 0) <= 0:
                continue
            a = decode_side(taxa, t, d, table)
            if min(len(a), len(taxa) - len(a)) < 4:
                continue
            left = set(a)
            yield a if taxa[0] in left else tuple(x for x in taxa if x not in left)


def balanced_splits(taxa, table, visit=None):
    """Positive balanced splits keyed by the side containing the first taxon.

    The input has increasing labels and canonical septet keys. Each node
    computes all of its candidates together. Tables at eight cells are
    consumed directly by their unique parent.
    """
    n = len(taxa)
    memo = {}

    def solve(width, cells):
        state = width, cells
        if state in memo:
            return memo[state]
        u = window(taxa, width, cells)
        if visit is not None:
            visit(state, u)
        if len(u) < 8:
            result = {}
        elif len(u) == 8:
            result = {}
            for rest in combinations(u[1:], 3):
                a = (u[0],) + rest
                value = four_by_four(a, tuple(x for x in u if x not in a), table)
                if value > 0:
                    result[a] = value
        else:
            result = dict.fromkeys(candidates(u, table))
            for w, js in block_children(n, width, cells):
                if not result:
                    break
                v = window(taxa, w, js)
                if len(v) < 8:
                    continue
                child = solve(w, js)
                for a in list(result):
                    left = set(a)
                    same = v[0] in left
                    c = tuple(x for x in v if (x in left) == same)
                    if min(len(c), len(v) - len(c)) < 4:
                        continue
                    value = child.get(c, 0)
                    if value == 0:
                        del result[a]
                    elif result[a] is None or value < result[a]:
                        result[a] = value
                del child
            assert all(v is not None and v > 0 for v in result.values())
        if len(cells) < 8:
            memo[state] = result
        return result

    return solve(1 << (n - 1).bit_length(), (0,))


def positive_full_splits(taxa, septets):
    """Yield every positive full QS-Net split with minimum side >=3 once.

    Taxa are distinct integers. Input weights are nonnegative with zero
    for missing entries. Balanced splits use increasing taxon order.
    """
    taxa = tuple(sorted(taxa))
    if len(taxa) < 7 or len(set(taxa)) != len(taxa):
        raise ValueError("at least seven distinct integer taxa required")
    universe = set(taxa)
    table = {}
    for (t, d), value in septets.items():
        k = septet_key(t, d)
        if not set(k[0] + k[1]) <= universe or value < 0:
            raise ValueError("nonnegative septet weights on supplied taxa required")
        if value:
            table[k] = table.get(k, 0) + value

    # For n>=7 the smaller three-taxon side specifies a unique full split.
    for t in combinations(sorted(taxa), 3):
        b = tuple(x for x in taxa if x not in t)
        value = right_minimum(t, b, table)
        if value > 0:
            yield (t, tuple(sorted(b))), value

    for a, value in balanced_splits(taxa, table).items():
        left = set(a)
        yield (a, tuple(x for x in taxa if x not in left)), value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON: sequences, sextets, or septets")
    args = parser.parse_args()
    with open(args.input) as handle:
        data = json.load(handle)
    if "septets" in data:
        taxa = data["taxa"]
        table = {}
        for row in data["septets"]:
            k = septet_key(row["left"], row["right"])
            table[k] = table.get(k, 0) + Fraction(str(row["weight"]))
        normalization = 1
    else:
        if "sequences" in data:
            seqs = {int(k): v for k, v in data["sequences"].items()}
            taxa, weights = tuple(seqs), alignment_sextets(seqs)
            normalization = 2 * len(next(iter(seqs.values())))
        else:
            taxa, weights = data["taxa"], {}
            for row in data["sextets"]:
                k = key(row["left"], row["right"])
                weights[k] = weights.get(k, 0) + Fraction(str(row["weight"]))
            normalization = 2
        table = dict(sparse_septets(taxa, weights))
    for (a, b), value in positive_full_splits(taxa, table):
        print(json.dumps({"left": a, "right": b,
                          "weight": str(Fraction(value) / normalization)}))


if __name__ == "__main__":
    main()
