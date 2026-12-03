"""Exact ordered-band alignment with induced-pair affine scoring."""

from dataclasses import dataclass
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations, product


def move_shape(shape, advancing):
    """Keep 0 for the time at the last band and rank subsequent times."""
    time = max(shape) + 1
    times = [time if i in advancing else rank for i, rank in enumerate(shape)]
    ranks = {value: rank for rank, value in enumerate(sorted({0, *times}))}
    return tuple(ranks[value] for value in times)


@dataclass(frozen=True)
class Costs:
    match: int = -2
    mismatch: int = 1
    opening: int = 2
    extension: int = 1


class Problem:
    def __init__(self, rows, bands, error=Fraction(0), costs=Costs()):
        self.rows = tuple(rows)
        self.bands = tuple(bands)
        self.costs = costs
        if not self.rows or any(not band for band in self.bands) or not 0 <= error < 1:
            raise ValueError("supply at least one row, nonempty bands, and 0 <= error < 1")
        self.k = len(self.rows)
        self.pairs = tuple(combinations(range(self.k), 2))
        self.end = tuple(map(len, self.rows))
        self.zero = (0,) * self.k
        self.accepted = tuple(
            tuple(frozenset(
                start for start in range(len(row) - len(band) + 1)
                if sum(x != y for x, y in zip(row[start:start+len(band)], band))
                <= len(band) * error
            ) for row in self.rows)
            for band in self.bands
        )
        self.lower, self.upper = self.corridors()

    def corridors(self):
        lower = [self.zero]
        for band, sites in zip(self.bands, self.accepted):
            earliest = tuple(min((s for s in row if s >= p), default=-1)
                             for p, row in zip(lower[-1], sites))
            if -1 in earliest:
                return None, None
            lower.append(tuple(s + len(band) for s in earliest))
        upper = [self.end]
        for band, sites in reversed(list(zip(self.bands, self.accepted))):
            upper.append(tuple(max(s for s in row if s + len(band) <= p)
                               for p, row in zip(upper[-1], sites)))
        return tuple(lower), tuple(reversed(upper))

    def substitution(self, left, right):
        return self.costs.match if left == right else self.costs.mismatch

    def step_cost(self, pos, shape, advancing):
        cost = 0
        for i, j in self.pairs:
            left, right = i in advancing, j in advancing
            if left and right:
                cost += self.substitution(self.rows[i][pos[i]], self.rows[j][pos[j]])
            elif left or right:
                continues = shape[i] > shape[j] if left else shape[j] > shape[i]
                cost += self.costs.extension
                if not continues:
                    cost += self.costs.opening
        return cost

    def block_cost(self, phase, pos):
        return sum(
            self.substitution(self.rows[i][pos[i]+offset], self.rows[j][pos[j]+offset])
            for i, j in self.pairs for offset in range(len(self.bands[phase]))
        )

    def edges(self, state):
        phase, pos, shape = state
        free = tuple(i for i, (p, limit) in enumerate(zip(pos, self.upper[phase]))
                     if p < limit)
        for size in range(1, len(free) + 1):
            for subset in combinations(free, size):
                advancing = frozenset(subset)
                next_pos = tuple(p + (i in advancing) for i, p in enumerate(pos))
                next_shape = move_shape(shape, advancing)
                yield (phase, next_pos, next_shape), self.step_cost(pos, shape, advancing)
        if phase < len(self.bands) and all(
                p in sites for p, sites in zip(pos, self.accepted[phase])):
            length = len(self.bands[phase])
            next_pos = tuple(p + length for p in pos)
            yield (phase + 1, next_pos, self.zero), self.block_cost(phase, pos)

    def columns(self, source, target):
        phase, pos, _ = source
        next_phase, next_pos, _ = target
        if phase != next_phase:
            for offset in range(len(self.bands[phase])):
                yield tuple(row[p+offset] for row, p in zip(self.rows, pos))
        else:
            yield tuple(row[p] if p < q else "-"
                        for row, p, q in zip(self.rows, pos, next_pos))


def pair_pattern(problem, i, j):
    """Projected suffix DP with three incoming affine modes."""
    p = Problem((problem.rows[i], problem.rows[j]), (), costs=problem.costs)
    p.bands = problem.bands
    p.accepted = tuple((entry[i], entry[j]) for entry in problem.accepted)
    p.lower = tuple((entry[i], entry[j]) for entry in problem.lower)
    p.upper = tuple((entry[i], entry[j]) for entry in problem.upper)
    table = {}
    modes = ((0, 0), (1, 0), (0, 1))
    for phase in range(len(p.bands), -1, -1):
        ranges = tuple(range(u, l-1, -1) for l, u in zip(p.lower[phase], p.upper[phase]))
        for pos in product(*ranges):
            for mode in modes:
                if phase == len(p.bands) and pos == p.end:
                    table[phase, pos, mode] = 0
                    continue
                options = []
                for (next_phase, next_pos, next_shape), cost in p.edges((phase, pos, mode)):
                    shape = pair_mode(*next_shape)
                    options.append(cost + table[next_phase, next_pos, shape])
                table[phase, pos, mode] = min(options)
    return table


def pair_mode(left, right):
    return int(left > right), int(right > left)


def suffix_bound(problem, constrained=True):
    if constrained:
        tables = tuple(pair_pattern(problem, i, j) for i, j in problem.pairs)
    else:
        free = Problem(problem.rows, (), costs=problem.costs)
        tables = tuple(pair_pattern(free, i, j) for i, j in problem.pairs)

    def heuristic(state):
        phase, pos, shape = state
        return sum(table[phase if constrained else 0, (pos[i], pos[j]),
                         pair_mode(shape[i], shape[j])]
                   for (i, j), table in zip(problem.pairs, tables))
    return heuristic


@dataclass(frozen=True)
class Result:
    cost: int
    alignment: tuple
    expanded: int
    generated: int


def solve(problem, heuristic=None):
    """Return an optimum with traceback, or None for individually infeasible bands."""
    if problem.lower is None:
        return None
    if heuristic is None:
        heuristic = suffix_bound(problem)
    start = (0, problem.zero, problem.zero)
    dist, parent = {start: 0}, {}
    queue = [(heuristic(start), 0, start)]
    expanded = 0
    while queue:
        _, past, state = heappop(queue)
        if dist[state] != past:
            continue
        expanded += 1
        phase, pos, _ = state
        if phase == len(problem.bands) and pos == problem.end:
            path = [state]
            while path[-1] != start:
                path.append(parent[path[-1]])
            path.reverse()
            alignment = tuple(col for a, b in zip(path, path[1:]) for col in problem.columns(a, b))
            return Result(past, alignment, expanded, len(dist))
        for next_state, cost in problem.edges(state):
            candidate = past + cost
            if next_state not in dist or candidate < dist[next_state]:
                dist[next_state] = candidate
                parent[next_state] = state
                heappush(queue, (candidate + heuristic(next_state), candidate, next_state))
    raise AssertionError("each feasible row chain can be synchronized")
