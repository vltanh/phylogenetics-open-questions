"""Exact metric-budgeted search for expected alignment metric accuracy."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cached_property
from heapq import heappop, heappush
from itertools import combinations, count
from math import floor, inf


def choose_rows(available):
    for width in range(1, len(available) + 1):
        yield from combinations(available, width)


@dataclass(frozen=True)
class Pair:
    left_size: int
    right_size: int
    match: tuple[tuple[Fraction, ...], ...]
    left_anchor: tuple[int | None, ...]
    right_anchor: tuple[int | None, ...]

    @cached_property
    def left_gap(self):
        return tuple(1 - sum(row) for row in self.match)

    @cached_property
    def right_gap(self):
        return tuple(1 - sum(row[j] for row in self.match) for j in range(self.right_size))

    def step(self, i, j, take_left, take_right):
        """Return loss and distance for a projected column."""
        if take_left and take_right:
            return 2 * (1 - self.match[i][j]), 2 * (self.left_anchor[i] != j)
        if take_left:
            return 1 - self.left_gap[i], int(self.left_anchor[i] is not None)
        if take_right:
            return 1 - self.right_gap[j], int(self.right_anchor[j] is not None)
        return 0, 0

    def labels(self):
        for i, row in enumerate(self.match):
            yield self.left_anchor[i], (self.left_gap[i], *row)
        for j in range(self.right_size):
            yield self.right_anchor[j], (self.right_gap[j], *(row[j] for row in self.match))


class Problem:
    """Row lengths, a full anchor display and pair match-posterior tables."""

    def __init__(self, lengths, anchor, tables):
        lengths = tuple(lengths)
        self.lengths = lengths
        self.anchor = tuple(tuple(sorted(col)) for col in anchor)
        rows = tuple(range(len(lengths)))
        if any(not col or len(set(col)) != len(col) or not set(col) <= set(rows) for col in self.anchor):
            raise ValueError("Anchor columns must be nonempty row subsets.")
        counts = [0] * len(rows)
        mates = {(a, b): [None] * lengths[a] for a in rows for b in rows if a != b}
        for col in self.anchor:
            for a, b in combinations(col, 2):
                if counts[a] >= lengths[a] or counts[b] >= lengths[b]:
                    raise ValueError("The anchor must consume each row exactly.")
                mates[a, b][counts[a]] = counts[b]
                mates[b, a][counts[b]] = counts[a]
            for a in col:
                counts[a] += 1
        if tuple(counts) != self.lengths:
            raise ValueError("The anchor must consume each row exactly.")
        self.pairs = {}
        for a, b in combinations(rows, 2):
            array = tuple(tuple(Fraction(x) for x in row) for row in tables[a, b])
            if len(array) != lengths[a] or any(len(row) != lengths[b] for row in array):
                raise ValueError("Match array has the wrong pair dimensions.")
            pair = Pair(lengths[a], lengths[b], array, tuple(mates[a, b]), tuple(mates[b, a]))
            if (any(p < 0 for row in array for p in row) or
                    any(g < 0 for g in (*pair.left_gap, *pair.right_gap))):
                raise ValueError("Match array must be nonnegative and substochastic.")
            self.pairs[a, b] = pair

    def step(self, at, col):
        loss = distance = 0
        chosen = set(col)
        for (a, b), pair in self.pairs.items():
            change, spend = pair.step(at[a], at[b], a in chosen, b in chosen)
            loss += change
            distance += spend
        return loss, distance

    @cached_property
    def anchor_loss(self):
        at = [0] * len(self.lengths)
        loss = 0
        for col in self.anchor:
            change, _ = self.step(at, col)
            loss += change
            for row in col:
                at[row] += 1
        return loss

    @cached_property
    def margin_prefix(self):
        margins = []
        for pair in self.pairs.values():
            for anchor_label, probabilities in pair.labels():
                index = 0 if anchor_label is None else anchor_label + 1
                other = probabilities[:index] + probabilities[index + 1:]
                if other:
                    margins.append(probabilities[index] - max(other))
        result = [0]
        for margin in sorted(margins):
            result.append(result[-1] + margin)
        return tuple(result)

    def bound_at_distance(self, distance):
        return max(distance - self.anchor_loss, self.anchor_loss + self.margin_prefix[distance])

    def outside_bound(self, radius):
        candidates = (self.bound_at_distance(d) for d in range(radius + 1, len(self.margin_prefix)))
        return min(candidates, default=inf)

    def global_radius(self):
        ceiling = min(len(self.margin_prefix) - 1, floor(2 * self.anchor_loss))
        return max(d for d in range(ceiling + 1) if self.margin_prefix[d] <= 0)


def pair_moves(i, j, pair):
    if i < pair.left_size:
        yield 1, 0
    if j < pair.right_size:
        yield 0, 1
    if i < pair.left_size and j < pair.right_size:
        yield 1, 1


def exact_pair_profiles(pair, limit):
    """Minimum suffix risk for each exact suffix distance up to limit."""
    rows, cols = pair.left_size, pair.right_size
    table = {(rows, cols): {0: 0}}
    for i in range(rows, -1, -1):
        for j in range(cols, -1, -1):
            if (i, j) == (rows, cols):
                continue
            best = {}
            for di, dj in pair_moves(i, j, pair):
                risk, distance = pair.step(i, j, di, dj)
                for remaining, tail in table[i + di, j + dj].items():
                    d = distance + remaining
                    if d <= limit:
                        best[d] = min(best.get(d, inf), risk + tail)
            table[i, j] = best
    return table


def unconstrained_pair_costs(pair):
    rows, cols = pair.left_size, pair.right_size
    table = {(rows, cols): 0}
    for i in range(rows, -1, -1):
        for j in range(cols, -1, -1):
            if (i, j) != (rows, cols):
                table[i, j] = min(pair.step(i, j, di, dj)[0] + table[i + di, j + dj]
                                  for di, dj in pair_moves(i, j, pair))
    return table


def convolve_bound(profiles, budget):
    best = {0: 0}
    for profile in profiles:
        next_best = {}
        for left, x in best.items():
            for right, y in profile.items():
                d = left + right
                if d <= budget:
                    next_best[d] = min(next_best.get(d, inf), x + y)
        best = next_best
    return min(best.values(), default=inf)


@dataclass(frozen=True)
class Node:
    at: tuple[int, ...]
    spent: int
    loss: Fraction
    previous: "Node | None"
    column: tuple[int, ...] = ()


@dataclass(frozen=True)
class SearchResult:
    display: tuple[tuple[int, ...], ...]
    radius: int
    loss: Fraction
    distance: int
    ball_lower: Fraction
    global_lower: Fraction
    expansions: int

    @property
    def ball_proved(self):
        return self.loss == self.ball_lower

    @property
    def global_proved(self):
        return self.loss == self.global_lower


def search(problem, radius=None, max_expansions=None, *, metric_bound=True):
    """Search a prescribed ball, or use the certified global radius by default."""
    if radius is None:
        radius = problem.global_radius()
    if radius < 0 or (max_expansions is not None and max_expansions < 0):
        raise ValueError("Radius and expansion budget must be nonnegative.")
    radius = min(radius, len(problem.margin_prefix) - 1)
    incumbent = problem.anchor
    incumbent_loss = problem.anchor_loss
    incumbent_distance = 0
    if metric_bound:
        tables = {edge: exact_pair_profiles(pair, radius) for edge, pair in problem.pairs.items()}

        def bound(at, budget):
            return convolve_bound((table[at[a], at[b]] for (a, b), table in tables.items()), budget)
    else:
        tables = {edge: unconstrained_pair_costs(pair) for edge, pair in problem.pairs.items()}

        def bound(at, budget):
            return sum(table[at[a], at[b]] for (a, b), table in tables.items())

    first = Node((0,) * len(problem.lengths), 0, 0, None)
    order = count()
    queue = [(bound(first.at, radius), next(order), first)]
    best = {(first.at, 0): 0}
    expansions = 0
    ball_lower = incumbent_loss
    while queue:
        lower, _, node = heappop(queue)
        if node.loss != best[node.at, node.spent]:
            continue
        if lower >= incumbent_loss:
            ball_lower = incumbent_loss
            break
        if max_expansions is not None and expansions == max_expansions:
            ball_lower = lower
            break
        expansions += 1
        available = [a for a, n in enumerate(problem.lengths) if node.at[a] < n]
        for col in choose_rows(available):
            risk, distance = problem.step(node.at, col)
            used = node.spent + distance
            if used > radius:
                continue
            g = node.loss + risk
            at = tuple(k + int(a in col) for a, k in enumerate(node.at))
            h = bound(at, radius - used)
            if g + h >= incumbent_loss or g >= best.get((at, used), inf):
                continue
            child = Node(at, used, g, node, col)
            best[at, used] = g
            if at == problem.lengths:
                path = []
                prev = child
                while prev.previous is not None:
                    path.append(prev.column)
                    prev = prev.previous
                incumbent = tuple(reversed(path))
                incumbent_loss = g
                incumbent_distance = used
            else:
                heappush(queue, (g + h, next(order), child))
    else:
        ball_lower = incumbent_loss

    global_lower = min(ball_lower, problem.outside_bound(radius))
    return SearchResult(incumbent, radius, incumbent_loss, incumbent_distance,
                        ball_lower, global_lower, expansions)


def first_improvement(problem):
    """Find the smallest AMA radius permitting lower loss, or certify no improvement."""
    best = search(problem)
    if best.loss == problem.anchor_loss:
        return None, best
    left, right = 1, best.radius
    while left < right:
        middle = (left + right) // 2
        result = search(problem, middle)
        if result.loss < problem.anchor_loss:
            right = middle
            best = result
        else:
            left = middle + 1
    return left, best
