"""Rational quadratic minimization on a tree cone, with primal and dual certificates."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, permutations

from candidate import distance, test
from star import vector


def project(sample, u):
    """Max-plus projection to the data hull with minimum coordinate zero."""
    offsets = [min(u[e] - y[e] for e in u) for _, y in sample]
    v = {e: max(y[e] + t for t, (_, y) in zip(offsets, sample, strict=True)) for e in u}
    low = min(v.values())
    return {e: v[e] - low for e in u}


def dot(a, b):
    return sum((c * x for c, x in zip(a, b, strict=True) if c), Q())


def solve(matrix):
    """Solve an augmented rational system with free variables set to zero."""
    a = [list(map(Q, row)) for row in matrix]
    n = len(a[0]) - 1
    pivots = []
    for col in range(n):
        r = len(pivots)
        pivot = next((k for k in range(r, len(a)) if a[k][col]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        scale = a[r][col]
        a[r] = [x / scale for x in a[r]]
        for i, row in enumerate(a):
            factor = row[col]
            if i != r and factor:
                a[i] = [v - factor * w if w else v
                        for v, w in zip(row, a[r], strict=True)]
        pivots.append(col)
    if any(row[-1] for row in a[len(pivots):]):
        return None
    x = [Q()] * n
    for i, j in enumerate(pivots):
        x[j] = a[i][-1]
    return tuple(x)


def diff(n, i, j):
    """Coefficient row of x[i] minus x[j] with x[0] fixed to zero."""
    return tuple(int(k == i) - int(k == j) for k in range(1, n))


def inequalities(sample, constraints):
    """Yield affine inequalities a dot (z,r) <= b in the first-coordinate gauge."""
    edges = tuple(sample[0][1])
    m = len(sample)
    for row in constraints:
        if len(row) != len(edges) or sum(row):
            raise ValueError("each cone row must be invariant under constant shifts")
        yield tuple(row[1:]) + (0,) * m, Q()
    for i, (_, y) in enumerate(sample):
        radii = tuple(-int(j == i) for j in range(m))
        for j, k in permutations(range(len(edges)), 2):
            yield diff(len(edges), j, k) + radii, y[edges[j]] - y[edges[k]]


def stationary(diag, rows, active):
    """Solve equality-constrained stationarity, allowing nonunique face minimizers."""
    basis = [rows[i] for i in active]
    n, k = len(diag), len(basis)
    matrix = []
    for i, weight in enumerate(diag):
        row = [0] * n
        row[i] = weight
        matrix.append(row + [a[i] for a, _ in basis] + [0])
    matrix.extend(list(a) + [0] * k + [b] for a, b in basis)
    answer = solve(matrix)
    if answer is None:
        return None
    return answer[:n], {i: t for i, t in zip(active, answer[n:], strict=True) if t}


def valid(diag, rows, x, dual):
    """Check feasibility, complementary slackness and exact gradient balance."""
    if any(dot(row, x) > rhs for row, rhs in rows):
        return False
    residual = [a * b for a, b in zip(diag, x, strict=True)]
    for i, multiplier in dual.items():
        row, rhs = rows[i]
        if multiplier < 0 or dot(row, x) != rhs:
            return False
        for j, a in enumerate(row):
            residual[j] += a * multiplier
    return not any(residual)


def exhaustive(diag, rows):
    """An optimal face has a stationary representative with an independent basis."""
    n = len(diag)
    for size in range(diag.count(0), n + 1):
        for basis in combinations(range(len(rows)), size):
            answer = stationary(diag, rows, basis)
            if answer is not None and valid(diag, rows, *answer):
                return answer
    raise ArithmeticError("no primal and dual optimum")


def minimize(diag, rows, x):
    """Feasible active-set search, followed by exhaustive search if needed."""
    active = set()
    seen = set()
    for _ in range(8 * (len(rows) + len(diag))):
        state = x, tuple(sorted(active))
        if state in seen:
            break
        seen.add(state)
        point, dual = stationary(diag, rows, state[1])
        p = tuple(b - a for a, b in zip(x, point, strict=True))
        if all(not a or not b for a, b in zip(p, diag, strict=True)):
            remove = next((i for i, t in dual.items() if t < 0), None)
            if remove is None:
                if not valid(diag, rows, x, dual):
                    raise ArithmeticError("invalid optimality certificate")
                return x, dual
            active.remove(remove)
            continue
        step, binding = Q(1), None
        for i, (a, rhs) in enumerate(rows):
            if i in active:
                continue
            slope = dot(a, p)
            if slope > 0:
                ratio = (rhs - dot(a, x)) / slope
                if ratio < step:
                    step, binding = ratio, i
        if binding is not None:
            active.add(binding)
        x = tuple(v + step * d for v, d in zip(x, p, strict=True))
    return exhaustive(diag, rows)


@dataclass(frozen=True)
class Optimum:
    point: dict
    radii: tuple
    value: Q
    dual: dict


def optimize(sample, constraints=()):
    """Minimize squared tropical distances with positive rational weights."""
    if not sample or any(p <= 0 for p, _ in sample):
        raise ValueError("a nonempty positive sample is required")
    edges = tuple(sample[0][1])
    if len(edges) < 2:
        raise ValueError("at least two coordinates are required")
    d = len(edges) - 1
    diag = (Q(),) * d + tuple(Q(p) for p, _ in sample)
    zero = dict.fromkeys(edges, Q())
    start = (Q(),) * d + tuple(distance(y, zero) for _, y in sample)
    rows = tuple(inequalities(sample, constraints))
    x, dual = minimize(diag, rows, start)
    point = dict(zip(edges, (Q(),) + x[:d], strict=True))
    radii = tuple(distance(y, point) for _, y in sample)
    if radii != x[d:]:
        raise ArithmeticError("nonminimal radius")
    value = sum((p * r**2 for (p, _), r in zip(sample, radii, strict=True)), Q())
    return Optimum(point, radii, value, dual)


def find_mean(n, sample):
    """Project an ambient optimum and check the rooted cut certificate."""
    positive = [(p, y) for p, y in sample if p]
    z = vector(n, project(positive, optimize(positive).point).values())
    if not test(n, positive, z)["is_mean"]:
        raise ArithmeticError("the projected point fails the cut test")
    return z
