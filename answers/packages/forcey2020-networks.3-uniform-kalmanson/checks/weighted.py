"""Recover common Kalmanson orders from exact voltage cuts."""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from pathlib import Path
import argparse
import json

from classify_uniform import normalize, resistance_matrix


def voltage_rows(matrix):
    """Bit sets of circular intervals, complemented away from position zero."""
    n = len(matrix)
    full = (1 << n) - 1
    if any(len(row) != n for row in matrix):
        raise ValueError("Expected a square terminal matrix.")
    if any(matrix[i][j] != matrix[j][i] for i in range(n) for j in range(i)):
        raise ValueError("The terminal matrix must be symmetric.")
    result = set()
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            levels = [matrix[i][x] - matrix[j][x] for x in range(n)]
            for threshold in set(levels):
                row = (1 << i) | sum(1 << x for x, d in enumerate(levels)
                                     if x != i and x != j and d <= threshold)
                result.add(full ^ row if row & 1 else row)
    return result


def orders(n, rows):
    """Enumerate every feasible order with the first terminal fixed."""
    full = (1 << n) - 1
    rows = frozenset(rows)
    if any(r < 0 or r > full or r & 1 for r in rows):
        raise ValueError("Rows must exclude the anchor and unknown positions.")

    @lru_cache(None)
    def follow(used):
        if used == full:
            return ()
        choices = full ^ used
        for row in rows:
            if 0 < row & used < row:
                choices &= row
        return tuple(x for x in range(n) if choices >> x & 1
                     and (used | (1 << x) == full or follow(used | (1 << x))))

    def emit(used, prefix):
        if used == full:
            yield prefix
        else:
            for x in follow(used):
                yield from emit(used | (1 << x), prefix + (x,))

    yield from emit(1 if n else 0, (0,) if n else ())


def positive(x):
    if isinstance(x, (float, bool)):
        raise ValueError("Use integers or quoted rationals.")
    x = Fraction(x)
    if x <= 0:
        raise ValueError("Expected a positive conductance.")
    return x


def assignments(data, m):
    if ("weights" in data) == ("box" in data):
        raise ValueError("Specify weights or a box of conductances.")
    if "box" in data:
        if len(data["box"]) != m:
            raise ValueError("Expected one interval per edge.")
        bounds = []
        for a, b in data["box"]:
            a, b = positive(a), positive(b)
            if a > b:
                raise ValueError("Reversed interval.")
            bounds.append((a, b) if a != b else (a,))
        yield from product(*bounds)
    else:
        if not data["weights"]:
            raise ValueError("The family of conductances is empty.")
        for w in data["weights"]:
            if len(w) != m:
                raise ValueError("Expected a conductance per edge.")
            yield tuple(map(positive, w))


def solve(data):
    n, edges, terminals = data["n"], data["edges"], data["terminals"]
    if type(n) is not int or n < 1 or any(type(x) is not int for e in edges for x in e):
        raise ValueError("Use integer vertex indices.")
    normalize(n, edges)
    if len(set(terminals)) != len(terminals) or any(
            type(x) is not int or x not in range(n) for x in terminals):
        raise ValueError("Expected distinct terminal vertices.")
    rows = set()
    for w in assignments(data, len(edges)):
        # Conductances are aligned with the input edge order.
        R = resistance_matrix(n, edges, w)
        rows |= voltage_rows([[R[i][j] for j in terminals] for i in terminals])
    perm = next(orders(len(terminals), rows), None)
    return {"order": None if perm is None else [terminals[i] for i in perm],
            "rows": [[v for i, v in enumerate(terminals) if mask >> i & 1]
                     for mask in sorted(rows)]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    print(json.dumps(solve(json.loads(parser.parse_args().instance.read_text())), indent=2))
