"""Exact incremental Carrillo–Lipman shadows under quasi-natural gaps."""
from itertools import combinations, product
from math import inf


def add_cost(a, b):
    if a == inf or b == inf:
        return inf
    return a + b


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def restricted_mask(mask, keep):
    return sum(1 << local for local, old in enumerate(keep) if mask & (1 << old))


class Transform:
    """Min-plus transition from any complete mask to every complete mask."""

    def __init__(self, opening):
        self.k = len(opening)
        self.size = 1 << self.k
        self.full = self.size - 1
        self.levels = [[] for _ in range(self.k + 1)]
        self.credit = {}
        row_sum = [[0] * self.size for _ in opening]
        for row, costs in enumerate(opening):
            for mask in range(1, self.size):
                low = mask & -mask
                row_sum[row][mask] = row_sum[row][mask ^ low] + costs[low.bit_length() - 1]
        for ones in range(self.size):
            available = self.full ^ ones
            zeros = available
            while True:
                self.levels[(ones | zeros).bit_count()].append((ones, zeros))
                self.credit[ones, zeros] = sum(row_sum[i][zeros] for i in indices(ones))
                if zeros == 0:
                    break
                zeros = (zeros - 1) & available

    def apply(self, value):
        """Compute min_p value[p] - credit(p ∩ q, (~p) ∩ (~q))."""
        lower = {(p, self.full ^ p): value[p] for p in range(self.size)}
        for level in reversed(self.levels[:-1]):
            for ones, zeros in level:
                free = self.full ^ ones ^ zeros
                bit = free & -free
                lower[ones, zeros] = min(lower[ones | bit, zeros], lower[ones, zeros | bit])
        for level in self.levels:
            for ones, zeros in level:
                best = add_cost(lower[ones, zeros], -self.credit[ones, zeros])
                for i in indices(ones):
                    best = min(best, lower[ones ^ (1 << i), zeros])
                for i in indices(zeros):
                    best = min(best, lower[ones, zeros ^ (1 << i)])
                lower[ones, zeros] = best
        return [lower[q, self.full ^ q] for q in range(self.size)]


class Instance:
    """The entry opening[i][j] is paid for a new gap in j against i."""

    def __init__(self, rows, opening, extension, substitution):
        self.rows = tuple(rows)
        self.lengths = tuple(map(len, rows))
        self.opening = opening
        self.extension = extension
        self.substitution = substitution
        self.k = len(rows)
        self.size = 1 << self.k
        self.transform = Transform(opening)

    def project(self, keep):
        return Instance(tuple(self.rows[i] for i in keep),
                        [[self.opening[i][j] for j in keep] for i in keep],
                        [[self.extension[i][j] for j in keep] for i in keep],
                        lambda i, j, a, b: self.substitution(keep[i], keep[j], a, b))

    def base(self, x, q):
        cost = 0
        for i, j in combinations(range(self.k), 2):
            a, b = q & (1 << i), q & (1 << j)
            if a and b:
                cost += self.substitution(i, j, self.rows[i][x[i]], self.rows[j][x[j]])
            elif a:
                cost += self.extension[i][j] + self.opening[i][j]
            elif b:
                cost += self.extension[j][i] + self.opening[j][i]
        return cost

    def cost(self, x, p, q):
        return self.base(x, q) - self.transform.credit[p & q, self.transform.full ^ (p | q)]

    def score(self, path):
        x, p, total = (0,) * self.k, 0, 0
        for q in path:
            total += self.cost(x, p, q)
            x, p = step(x, q), q
        if x != self.lengths:
            raise ValueError("Path does not consume every row")
        return total

    def productive(self, x):
        available = sum(1 << i for i, (used, length) in enumerate(zip(x, self.lengths))
                        if used < length)
        take = available
        while take:
            yield take
            take = (take - 1) & available


def step(x, q):
    return tuple(value + int(bool(q & (1 << i))) for i, value in enumerate(x))


def backstep(x, q):
    return tuple(value - int(bool(q & (1 << i))) for i, value in enumerate(x))


def tables(instance, admits=lambda x, p: True, allow_reset=True):
    """Return forward and backward distances at every labelled vertex."""
    size = instance.size
    coords = list(product(*(range(length + 1) for length in instance.lengths)))
    start, end = coords[0], coords[-1]
    forward = {x: [inf] * size for x in coords}
    backward = {x: [inf] * size for x in coords}
    if admits(start, 0):
        forward[start][0] = 0
    for x in coords:
        f = forward[x]
        if allow_reset and admits(x, 0):
            f[0] = min(f)
        if all(value == inf for value in f):
            continue
        departure = instance.transform.apply(f)
        for q in instance.productive(x):
            y = step(x, q)
            if admits(y, q):
                forward[y][q] = add_cost(departure[q], instance.base(x, q))
    for x in reversed(coords):
        if x == end:
            backward[x] = [0 if admits(x, p) else inf for p in range(size)]
            continue
        arrival = [inf] * size
        for q in instance.productive(x):
            arrival[q] = add_cost(instance.base(x, q), backward[step(x, q)][q])
        continuation = instance.transform.apply(arrival)
        if allow_reset and admits(x, 0):
            continuation = [min(value, continuation[0]) for value in continuation]
        backward[x] = [value if admits(x, p) else inf for p, value in enumerate(continuation)]
    return forward, backward


def traceback(instance, forward):
    """Recover one optimum and erase any score-neutral resets."""
    x = instance.lengths
    start = (0,) * instance.k
    p = min(range(instance.size), key=forward[x].__getitem__)
    value = forward[x][p]
    if value == inf:
        raise ValueError("No complete alignment")
    reversed_path = []
    while x != start:
        if p == 0:
            p = next(q for q in range(1, instance.size) if forward[x][q] == value)
        y = backstep(x, p)
        old = next(q for q in range(instance.size)
                   if add_cost(forward[y][q], instance.cost(y, q, p)) == value)
        reversed_path.append(p)
        x, p = y, old
        value = forward[x][p]
    return list(reversed(reversed_path))


def incremental(instance, incumbent):
    """Construct all consecutive-dimensional labelled shadows and one optimum."""
    n = instance.k
    full_set = tuple(range(n))
    shadows = {}
    statistics = []
    for k in range(2, n + 1):
        level = []
        for rows in combinations(full_set, k):
            part = instance if rows == full_set else instance.project(rows)
            children = [(keep, shadows[tuple(rows[i] for i in keep)])
                        for keep in combinations(range(k), k - 1)] if k > 2 else []

            def admitted(x, p):
                return all((tuple(x[i] for i in keep), restricted_mask(p, keep)) in shadow
                           for keep, shadow in children)

            forward, backward = tables(part, admitted, allow_reset=rows != full_set)
            optimum = min(forward[part.lengths])
            if rows == full_set:
                return optimum, traceback(instance, forward), statistics, shadows
            before = part.score([restricted_mask(p, rows) for p in incumbent])
            level.append((rows, optimum, before, forward, backward))
        slack = sum(before - optimum for _, optimum, before, _, _ in level)
        assert slack >= 0
        for rows, optimal, _, forward, backward in level:
            shadows[rows] = {(x, p) for x, values in forward.items()
                             for p, f in enumerate(values) if add_cost(f, backward[x][p]) <= optimal + slack}
        statistics.append((k, slack, sum(len(shadows[rows]) for rows, *_ in level)))
    raise ValueError("At least two rows are required")
