"""Exact minimum bounded-face count up to a supplied cap."""

from fractions import Fraction
from itertools import combinations

from maps import templates
from events import bounds
from ports import Ports, assign, partitions_direct, shifts, shrink
from routing import cut_tests, feasible


def rational(x):
    if isinstance(x, bool) or not isinstance(x, (int, str, Fraction)):
        raise ValueError("Use integers or quoted fractions for exact edge lengths")
    return Fraction(x)


def rational_matrix(rows):
    n = len(rows)
    if not n or any(len(row) != n for row in rows):
        raise ValueError("Expected a square nonempty matrix")
    d = tuple(tuple(rational(x) for x in row) for row in rows)
    if any(d[i][i] != 0 for i in range(n)) or any(
            d[i][j] != d[j][i] or d[i][j] < 0 for i, j in combinations(range(n), 2)):
        raise ValueError("Expected a symmetric nonnegative matrix with zero diagonal")
    return d


def matrix(n, weights):
    """Sum the weighted circular splits. Gap i follows terminal i."""
    degree = [0] * n
    column = [[0] * n for _ in range(n)]
    for (i, j), w in weights.items():
        if not (0 <= i < j < n and w >= 0):
            raise ValueError("Invalid pair of gaps or negative weight")
        degree[i] += w
        degree[j] += w
        column[j][i] = w
    d = [[0] * n for _ in range(n)]
    for j in range(n - 1):
        internal = 0
        for i in range(j, -1, -1):
            internal += column[j][i]
            d[i][j + 1] = d[j + 1][i] = d[i][j] + degree[j] - 2 * internal
    return tuple(map(tuple, d))


def coefficients(d):
    n = len(d)
    weights = {}
    for i, j in combinations(range(n), 2):
        a, b = (i + 1) % n, (j + 1) % n
        w = Fraction(d[i][j] + d[a][b] - d[i][b] - d[a][j], 2)
        if w < 0:
            raise ValueError("Negative circular split coefficient")
        if w:
            weights[i, j] = w
    if matrix(n, weights) != d:
        raise ValueError("Not a circular split metric in the prescribed order")
    return weights


def restrict(d, indices):
    return tuple(tuple(d[i][j] for j in indices) for i in indices)


def divide(d, support):
    """Separate a zero pair or consecutive blocks whose distances factor at x."""
    n = len(d)
    for i, j in combinations(range(n), 2):
        if not d[i][j]:
            if j == i + 1 or (i == 0 and j == n - 1):
                return (restrict(d, [k for k in range(n) if k != j]),)
            return (restrict(d, range(i, j)),
                    restrict(d, [*range(j, n), *range(i)]))
    # Relative to x the side excluding x has terminal positions i+1 through j.
    # A gap g separates additive blocks exactly when no such interval straddles g.
    for x in range(n):
        right = [0] * n
        for a, b in support:
            i, j = (a - x) % n, (b - x) % n
            if i > j:
                i, j = j, i
            if j > right[i]:
                right[i] = j
        end = 0
        for g in range(1, n - 1):
            end = max(end, right[g - 1])
            if end <= g:
                order = [(x + k) % n for k in range(1, n)]
                return (restrict(d, [x] + order[:g]),
                        restrict(d, [x] + order[g:]))
    return ()


def pieces(d):
    """These irreducible positive instances have additive optima."""
    pending = [d]
    while pending:
        d = pending.pop()
        n = len(d)
        weights = coefficients(d)
        if n < 4:
            continue
        core = {edge: w for edge, w in weights.items() if edge[1] - edge[0] not in (1, n - 1)}
        if not core:
            continue
        trimmed = matrix(n, core)
        blocks = divide(trimmed, core)
        if blocks:
            pending.extend(blocks)
        else:
            yield n, tuple(sorted(core))


def exact_face(n, support, f, direct=False):
    orders = tuple(shifts(n, support))
    if f < 1 or (not direct and orders[0].faults > 2 * max(1, 3 * f - 3)):
        return False
    for ports in orders:
        arrangements = {}
        for edges, roles in templates(f):
            flags = tuple(only for _, only in roles)
            if flags not in arrangements:
                iterator = partitions_direct(n, flags) if direct else ports.placements(flags)
                arrangements[flags] = tuple(iterator)
            for starts in arrangements[flags]:
                tests = cut_tests(f, ports.support, assign(starts, roles))
                if feasible(f, edges, tests):
                    return True
    return False


def compress(pending, cap):
    """Produce additive support instances or reject on the run bound."""
    result = []
    budget_used = 0
    for n, support in pending:
        ports = Ports(n, support)
        # One cycle permits two groups, higher ranks f permit 6f-6.
        budget_used += 1 if ports.faults <= 2 else 1 + (ports.faults + 5) // 6
        if budget_used > cap:
            return None
        result.append(shrink(ports))
    return tuple(result)


def kernel(rows, cap):
    """Return unit-weight supports with additive optima, or None for a proved rejection."""
    if type(cap) is not int or cap < 0:
        raise ValueError("Use a nonnegative integer cap")
    return compress(pieces(rational_matrix(rows)), cap)


def minimum(rows, cap, direct=False):
    """Return the optimum if at most cap, else None. Zero terminal distances are allowed."""
    if type(cap) is not int or cap < 0:
        raise ValueError("Use a nonnegative integer cap")
    d = rational_matrix(rows)
    instances = pieces(d) if direct else compress(pieces(d), cap)
    if instances is None:
        return None
    result = 0
    for n, support in instances:
        if direct:
            reduced = ((n, support),)
        else:
            lower, upper = bounds(support)
            if result + lower > cap:
                return None
            if lower == upper:
                result += lower
                continue
            reduced = pieces(matrix(n, dict.fromkeys(support, 1)))
        for size, cols in reduced:
            for f in range(1, cap - result + 1):
                if exact_face(size, cols, f, direct):
                    result += f
                    break
            else:
                return None
    return result


def optimal(rows, candidate_faces):
    """The caller must first check that the supplied graph realizes the input."""
    return candidate_faces == 0 or minimum(rows, candidate_faces - 1) is None
