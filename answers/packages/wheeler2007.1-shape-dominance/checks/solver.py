"""Reference exact profile merge and shared-suffix shape dominance."""

from dataclasses import dataclass
from itertools import accumulate, product

MATCH, LEFT, RIGHT = range(3)
MOVES = ((1, 0), (0, 1), (1, 1))


@dataclass
class Profile:
    rows: tuple[str, ...]

    def __post_init__(self):
        self.length = len(self.rows[0])
        self.count = [tuple(accumulate((c != "-" for c in row), initial=0))
                      for row in self.rows]
        self.next = []
        for row in self.rows:
            anchors = [None] * (self.length + 1)
            for i in range(self.length - 1, -1, -1):
                anchors[i] = i if row[i] != "-" else anchors[i + 1]
            self.next.append(anchors)


@dataclass
class Costs:
    base: object
    open: object
    close: object

    def step(self, pair, x, y, previous, event):
        value = self.base(pair, x, y, event)
        if previous != event:
            if previous != MATCH:
                value += self.close(pair, x, y, previous)
            if event != MATCH:
                value += self.open(pair, x, y, event)
        return value

    def finish(self, pair, x, y, previous):
        return self.close(pair, x, y, previous) if previous != MATCH else 0


class Merge:
    def __init__(self, left, right, costs):
        self.left, self.right, self.costs = left, right, costs
        self.pairs = tuple(product(range(len(left.rows)), range(len(right.rows))))

    def initial(self):
        return (MATCH,) * len(self.pairs)

    def advance(self, i, j, shape, move):
        di, dj = move
        updated = []
        value = 0
        for pair, previous in zip(self.pairs, shape, strict=True):
            u, v = pair
            left = di and self.left.rows[u][i] != "-"
            right = dj and self.right.rows[v][j] != "-"
            if left or right:
                event = MATCH if left and right else LEFT if left else RIGHT
                value += self.costs.step(
                    pair, self.left.count[u][i], self.right.count[v][j], previous, event
                )
                updated.append(event)
            else:
                updated.append(previous)
        return tuple(updated), value

    def finish(self, shape):
        return sum(self.costs.finish(pair, self.left.count[u][-1],
                                     self.right.count[v][-1], previous)
                   for pair, previous in zip(self.pairs, shape, strict=True)
                   for u, v in (pair,))

    def shared_excess(self, i, j, s, t):
        """Return (exact maximum suffix excess, independent-pair upper bound)."""
        changed = []
        left_columns, right_columns = set(), set()
        for pair, first, second in zip(self.pairs, s, t, strict=True):
            if first == second:
                continue
            u, v = pair
            x, y = self.left.next[u][i], self.right.next[v][j]
            changed.append((pair, first, second, x, y))
            if x is not None:
                left_columns.add(x)
            if y is not None:
                right_columns.add(y)

        left_rank = {x: rank for rank, x in enumerate(sorted(left_columns), 1)}
        right_rank = {y: rank for rank, y in enumerate(sorted(right_columns), 1)}
        a, b = len(left_rank), len(right_rank)
        horizontal = [[0] * (b + 2) for _ in range(a + 1)]
        vertical = [[0] * (a + 2) for _ in range(b + 1)]
        simultaneous = [[0] * (b + 1) for _ in range(a + 1)]
        terminal = upper = 0
        for pair, first, second, x, y in changed:
            u, v = pair
            left_count = self.left.count[u][i]
            right_count = self.right.count[v][j]

            def delta(event):
                return (
                    self.costs.step(pair, left_count, right_count, first, event)
                    - self.costs.step(pair, left_count, right_count, second, event)
                )

            if x is None and y is None:
                value = (
                    self.costs.finish(pair, left_count, right_count, first)
                    - self.costs.finish(pair, left_count, right_count, second)
                )
                terminal += value
                upper += value
                continue
            h = left_rank.get(x, a + 1)
            k = right_rank.get(y, b + 1)
            choices = []
            if x is not None:
                value = delta(LEFT)
                horizontal[h][0] += value
                horizontal[h][k] -= value
                choices.append(value)
            if y is not None:
                value = delta(RIGHT)
                vertical[k][0] += value
                vertical[k][h] -= value
                choices.append(value)
            if x is not None and y is not None:
                value = delta(MATCH)
                simultaneous[h][k] += value
                choices.append(value)
            upper += max(choices)

        horizontal = [list(accumulate(row)) for row in horizontal]
        vertical = [list(accumulate(column)) for column in vertical]
        best = [[0] * (b + 1) for _ in range(a + 1)]
        for h in range(a + 1):
            for k in range(b + 1):
                options = []
                if h:
                    options.append(best[h - 1][k] + horizontal[h][k])
                if k:
                    options.append(best[h][k - 1] + vertical[k][h])
                if h and k:
                    weight = horizontal[h][k] + vertical[k][h] + simultaneous[h][k]
                    options.append(best[h - 1][k - 1] + weight)
                if options:
                    best[h][k] = max(options)
        return terminal + best[a][b], upper

    def solve(self, prune=False):
        """Return the minimum cross-profile cost and a minimizing merge path."""
        m, n = self.left.length, self.right.length
        cells = [[{} for _ in range(n + 1)] for _ in range(m + 1)]
        cells[0][0][self.initial()] = (0, ())
        for i in range(m + 1):
            for j in range(n + 1):
                cell = cells[i][j]
                if prune:
                    shapes = list(cell)
                    for t in shapes:
                        if t not in cell:
                            continue
                        for s in shapes:
                            if s == t or s not in cell:
                                continue
                            excess, _ = self.shared_excess(i, j, s, t)
                            if cell[s][0] + excess <= cell[t][0]:
                                del cell[t]
                                break
                for di, dj in MOVES:
                    if i + di > m or j + dj > n:
                        continue
                    destination = cells[i + di][j + dj]
                    for shape, (prefix, path) in cell.items():
                        new_shape, increment = self.advance(i, j, shape, (di, dj))
                        candidate = prefix + increment
                        if new_shape not in destination or candidate < destination[new_shape][0]:
                            destination[new_shape] = candidate, path + ((di, dj),)
        return min((value + self.finish(shape), path)
                   for shape, (value, path) in cells[m][n].items())
