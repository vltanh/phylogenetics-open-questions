"""Exact signed-partition scoring and one-edge refinement for ABA windows."""

from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import combinations


class Components:
    def __init__(self, vertices):
        self.parents = dict.fromkeys(vertices)
        for i in self.parents:
            self.parents[i] = i

    def find(self, x):
        while x != self.parents[x]:
            self.parents[x] = self.parents[self.parents[x]]
            x = self.parents[x]
        return x

    def union(self, x, y):
        a, b = self.find(x), self.find(y)
        self.parents[max(a, b)] = min(a, b)


def links(columns):
    for head, *rest in columns:
        for x in rest:
            yield head, x


def partition(vertices, glues):
    sets = Components(vertices)
    for a, b in glues:
        sets.union(a, b)
    return {x: sets.find(x) for x in vertices}


def score(labels, weights):
    return sum(w for (a, b), w in weights.items() if labels[a] == labels[b])


class Interface:
    def __init__(self, vertices, exterior, windows, weights):
        self.labels = partition(vertices, exterior)
        self.windows = tuple(tuple(self.labels[x] for x in row) for row in windows)
        incidence = tuple(x for row in self.windows for x in row)
        self.active = frozenset(incidence)
        self.injective = len(self.active) == len(incidence)
        self.weights = defaultdict(int)
        for (a, b), weight in weights.items():
            x, y = self.labels[a], self.labels[b]
            if x != y and x in self.active and y in self.active:
                self.weights[min(x, y), max(x, y)] += weight

    def gain(self, columns):
        mapped = tuple(tuple(self.labels[x] for x in col) for col in columns)
        after = partition(self.active, links(mapped))
        return score(after, self.weights)

    def column_gain(self, column):
        mapped = sorted(self.labels[x] for x in column)
        return sum(self.weights.get(pair, 0) for pair in combinations(mapped, 2))

    def align(self, windows):
        if not self.injective:
            return max(alignments(windows), key=self.gain)
        lengths = tuple(map(len, windows))
        first = (0,) * len(windows)

        @cache
        def best(pos):
            if pos == lengths:
                return 0, None, None
            options = (
                (self.column_gain(column) + best(after)[0], column, after)
                for column, after in moves(windows, pos)
            )
            return max(options, key=lambda option: option[0])

        result = []
        pos = first
        while pos != lengths:
            _, column, pos = best(pos)
            result.append(column)
        return tuple(result)


def moves(windows, pos):
    free = [i for i, at in enumerate(pos) if at < len(windows[i])]
    for size in range(1, len(free) + 1):
        for selected in combinations(free, size):
            col = tuple(windows[i][pos[i]] for i in selected)
            after = tuple(at + (i in selected) for i, at in enumerate(pos))
            yield col, after


def alignments(windows, pos=None):
    if pos is None:
        pos = (0,) * len(windows)
    if all(at == len(row) for at, row in zip(pos, windows)):
        yield ()
        return
    for col, after in moves(windows, pos):
        for tail in alignments(windows, after):
            yield (col,) + tail


@dataclass(frozen=True)
class Block:
    windows: tuple
    columns: tuple

    def __post_init__(self):
        touched = [x for row in self.windows for x in row]
        if len(touched) != len(set(touched)):
            raise ValueError("windows of a block must have distinct positions")
        if any(not col for col in self.columns):
            raise ValueError("alignment has an empty column")
        if set(x for col in self.columns for x in col) != set(touched):
            raise ValueError("alignment must use precisely the block positions")
        owner = {x: i for i, row in enumerate(self.windows) for x in row}
        histories = [[] for _ in self.windows]
        for col in self.columns:
            memberships = [owner[x] for x in col]
            if len(memberships) != len(set(memberships)):
                raise ValueError("a window advances at most once per column")
            for x in col:
                histories[owner[x]].append(x)
        if tuple(map(tuple, histories)) != self.windows:
            raise ValueError("alignment must consume each window in order")


def glue_all(base, blocks):
    return (*base, *(pair for block in blocks for pair in links(block.columns)))


def rethread(rows, labels):
    """A stable row-coordinate edge stream, including distinct virtual ends."""
    for i, row in enumerate(rows):
        path = (-(2*i+1), *(labels[x] for x in row), -(2*i+2))
        for j, (a, b) in enumerate(zip(path, path[1:])):
            yield i, j-1, a, b


def refine(rows, base, schedule, weights, propose=None):
    """Sweep named blocks, accept strict gains and preserve the row paths.

    A supplied proposal callback receives an Interface and current Block.
    The default exact local solver is intended for small test cases.
    """
    rows, base, blocks = tuple(map(tuple, rows)), tuple(base), list(schedule)
    ids = [x for row in rows for x in row]
    coordinates = {x: (i, j) for i, row in enumerate(rows) for j, x in enumerate(row)}
    if len(coordinates) != len(ids) or any(x < 0 for x in ids):
        raise ValueError("residue identifiers must be distinct nonnegative integers")
    for block in blocks:
        for window in block.windows:
            if window:
                row, start = coordinates[window[0]]
                if rows[row][start:start + len(window)] != window:
                    raise ValueError("a refinement window must be contiguous in one row")
    current = partition(ids, glue_all(base, blocks))
    history = [score(current, weights)]
    while True:
        moved = False
        for i, block in enumerate(blocks):
            external = glue_all(base, blocks[:i] + blocks[i+1:])
            interface = Interface(ids, external, block.windows, weights)
            candidate = (interface.align(block.windows) if propose is None else
                         propose(interface, block))
            replacement = Block(block.windows, tuple(candidate))
            delta = interface.gain(replacement.columns) - interface.gain(block.columns)
            if delta > 0:
                blocks[i] = replacement
                current = partition(ids, glue_all(base, blocks))
                history.append(history[-1] + delta)
                assert history[-1] == score(current, weights)
                moved = True
        if not moved:
            return tuple(blocks), tuple(history), tuple(rethread(rows, current))


def independent_set_instance(n, conflicts, length=2):
    """One shared exterior class and a simple old chain of multiplicity 2n."""
    if n == 0 or length < 2:
        raise ValueError("use positive n and length at least two")
    rows = tuple(tuple(length*i+j for j in range(length)) for i in range(2*n))
    base = tuple((rows[0][0], rows[i][0]) for i in range(1, n))
    candidates = tuple(row[1] for row in rows[n:])
    weights = {(rows[0][0], v): 1 for v in candidates}
    for i, j in conflicts:
        weights[candidates[i], candidates[j]] = -(n+1)
    old = Block(rows, tuple(zip(*rows)))
    return rows, base, weights, old


def realize_subset(rows, chosen):
    n = len(rows) // 2
    columns = [(row[0],) for row in rows[n:]]
    for i, hub in enumerate(rows[:n]):
        columns.append((hub[0], rows[n+i][1]) if i in chosen else (hub[0],))
    for i, row in enumerate(rows):
        after = 2 if i >= n and i-n in chosen else 1
        columns.extend((x,) for x in row[after:])
    return tuple(columns)
