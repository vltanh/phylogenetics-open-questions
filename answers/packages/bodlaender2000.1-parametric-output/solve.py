"""Exact parametric allocation on a supplied path decomposition."""
from dataclasses import dataclass
from fractions import Fraction as Q
from heapq import merge
from itertools import product
import json
import sys


@dataclass(frozen=True)
class Line:
    slope: Q
    intercept: Q
    trace: tuple

    def at(self, t):
        return self.slope * t + self.intercept


def lower(candidates):
    """Candidates arrive in decreasing slope order. Retain right limits."""
    hull = []
    for line in candidates:
        while hull:
            start, old = hull[-1]
            if old.slope == line.slope:
                if old.intercept <= line.intercept:
                    break
            else:
                assert old.slope > line.slope
                crossing = (line.intercept - old.intercept) / (old.slope - line.slope)
                if crossing > start:
                    hull.append((crossing, line))
                    break
            hull.pop()
        else:
            hull.append((Q(0), line))
    return hull


def add(left, right):
    i = j = 0
    while True:
        a, b = left[i][1], right[j][1]
        yield Line(a.slope + b.slope, a.intercept + b.intercept, (a, b))
        u = left[i + 1][0] if i + 1 < len(left) else None
        v = right[j + 1][0] if j + 1 < len(right) else None
        if u is None and v is None:
            return
        if v is None or (u is not None and u <= v):
            i += 1
        if u is None or (v is not None and v <= u):
            j += 1


def compose(left, right):
    options = {}
    for (a, mid), x in left.items():
        for (other, b), y in right.items():
            if mid == other:
                options.setdefault((a, b), []).append(add(x, y))
    return {key: lower(merge(*seq, key=lambda z: -z.slope))
            for key, seq in options.items()}


def tree(matrix, start, end):
    if end == start + 1:
        return matrix[start]
    mid = (start + end) // 2
    return compose(tree(matrix, start, mid), tree(matrix, mid, end))


def assignment(line):
    if not line.trace or not isinstance(line.trace[0], Line):
        yield from line.trace
    else:
        for child in line.trace:
            yield from assignment(child)


def tables(bags, unary, edges):
    m = len(unary)
    if not m or not unary[0]:
        raise ValueError("Provide modules and processors")
    p = len(unary[0])
    if any(len(row) != p for row in unary):
        raise ValueError("Inconsistent processor counts")
    first = {}
    prev = set()
    groups = [[] for _ in bags]
    for i, bag in enumerate(bags):
        current = set(bag)
        if len(bag) != len(current):
            raise ValueError("A bag repeats a vertex")
        for u in current - prev:
            if u in first or u not in range(m):
                raise ValueError("Invalid module interval")
            first[u] = i
        prev = current
    if len(first) != m:
        raise ValueError("A vertex is absent")
    for u, v, table in edges:
        if u not in first or v not in first or len(table) != p or any(len(row) != p for row in table):
            raise ValueError("Invalid edge table")
        i = max(first[u], first[v])
        if u not in bags[i] or v not in bags[i]:
            raise ValueError("An edge has no bag")
        groups[i].append((u, v, table))
    old = {(): {}}
    for i, bag in enumerate(bags):
        new = {}
        mat = {}
        for b in product(range(p), repeat=len(bag)):
            values = new[b] = dict(zip(bag, b))
            born = tuple((v, values[v]) for v in bag if first[v] == i)
            terms = [unary[v][z] for v, z in born]
            terms.extend(table[values[u]][values[v]] for u, v, table in groups[i])
            f = Line(sum((Q(a) for a, _ in terms), Q(0)),
                     sum((Q(b0) for _, b0 in terms), Q(0)), born)
            for a, previous in old.items():
                if all(values[v] == previous[v] for v in bag if v in previous):
                    mat[a, b] = [(Q(0), f)]
        yield mat
        old = new
    yield {(a, ()): [(Q(0), Line(Q(0), Q(0), ()))] for a in old}


def solve(bags, unary, edges):
    matrix = list(tables(bags, unary, edges))
    return tree(matrix, 0, len(matrix))[(), ()]


def results(bags, unary, edges):
    for start, line in solve(bags, unary, edges):
        values = dict(assignment(line))
        yield dict(start=str(start), slope=str(line.slope), intercept=str(line.intercept),
                   allocation=[values[v] for v in range(len(unary))])


if __name__ == "__main__":
    for piece in results(**json.load(sys.stdin)):
        print(json.dumps(piece))
