"""A blockwise affine-gap support oracle and exact planar hull enumeration."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import product

from blocks import edge_blocks, glue


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


@dataclass(frozen=True)
class Scoring:
    # Coordinates are matches, mismatches, gap spaces, and affine gap runs by default.
    equal: tuple = (1, 0, 0, 0)
    unequal: tuple = (0, 1, 0, 0)
    space: tuple = (0, 0, 1, 0)
    opening: tuple = (0, 0, 0, 1)
    substitutions: dict | None = None

    def substitution(self, a, b):
        fallback = self.equal if a == b else self.unequal
        if self.substitutions is None:
            return fallback
        return self.substitutions.get(tuple(sorted((a, b))), fallback)

    def __post_init__(self):
        dimension = len(self.equal)
        if not dimension or any(len(x) != dimension for x in (self.unequal, self.space, self.opening)):
            raise ValueError("feature vectors must share a positive dimension")
        if self.substitutions and any(len(x) != dimension for x in self.substitutions.values()):
            raise ValueError("a substitution feature vector has the wrong dimension")


@dataclass(frozen=True)
class Cell:
    summary: tuple
    rank: tuple
    prev: tuple | None = None
    column: tuple = ()


def block_support(sequences, row_ids, edges, scoring, objectives, required=()):
    """Exact support with lexicographic secondary objectives."""
    coord_index = {row: i for i, row in enumerate(row_ids)}
    local_edges = [(coord_index[u], coord_index[v], weight) for (u, v), weight in edges.items()]
    constraints = []
    for separator, trace in required:
        positions = [coord_index[i] for i in separator]
        counts = dict.fromkeys(separator, 0)
        next_columns = {}
        for column in trace:
            next_columns[tuple(counts[i] for i in separator)] = column
            for i, _ in column:
                counts[i] += 1
        constraints.append((set(separator), positions, next_columns))
    length = tuple(len(sequences[row]) for row in row_ids)
    first = (0,) * len(length)
    no_gap = (0,) * len(local_edges)
    zero = (0,) * len(scoring.equal)
    dp = {first: {no_gap: Cell(zero, (0,) * len(objectives))}}
    for prefix in product(*(range(n + 1) for n in length)):
        if prefix not in dp:
            continue
        available = sum(1 << i for i, n in enumerate(length) if prefix[i] < n)
        for move in range(1, 1 << len(length)):
            if move & ~available:
                continue
            chosen = tuple(bool(move & (1 << i)) for i in range(len(length)))
            letters = [sequences[row_ids[i]][prefix[i]] if letter else None
                       for i, letter in enumerate(chosen)]
            next_prefix = tuple(p + letter for p, letter in zip(prefix, chosen))
            column = tuple((row_ids[i], prefix[i]) for i, letter in enumerate(chosen) if letter)
            admissible = True
            for separator, positions, next_columns in constraints:
                view = tuple(item for item in column if item[0] in separator)
                if view and view != next_columns.get(tuple(prefix[i] for i in positions)):
                    admissible = False
                    break
            if not admissible:
                continue
            targets = dp.setdefault(next_prefix, {})
            for last, record in dp[prefix].items():
                new_last = list(last)
                summary = list(record.summary)
                for k, (i, j, weight) in enumerate(local_edges):
                    a, b = letters[i], letters[j]
                    if a is None and b is None:
                        continue
                    if a is not None and b is not None:
                        term = scoring.substitution(a, b)
                        new_last[k] = 0
                    else:
                        new_last[k] = 1 if a is not None else 2
                        term = scoring.space
                        if new_last[k] != last[k]:
                            term = tuple(s + t for s, t in zip(term, scoring.opening))
                    for axis, contribution in enumerate(term):
                        summary[axis] += weight * contribution
                state = tuple(new_last)
                rank = tuple(dot(summary, objective) for objective in objectives)
                if state not in targets or targets[state].rank < rank:
                    targets[state] = Cell(tuple(summary), rank, (prefix, last), column)

    if length not in dp:
        return None
    last, cell = max(dp[length].items(), key=lambda item: item[1].rank)
    summary = cell.summary
    columns = []
    while cell.prev is not None:
        columns.append(cell.column)
        prefix, last = cell.prev
        cell = dp[prefix][last]
    return summary, tuple(reversed(columns))


class BlockOracle:
    """A fixed row set and interaction graph, reusable for score directions."""

    def __init__(self, sequences, weights, scoring):
        self.sequences = tuple(sequences)
        self.weights = dict(weights)
        if any(not (0 <= u < v < len(self.sequences)) or weight < 0
               for (u, v), weight in self.weights.items()):
            raise ValueError("use canonical row pairs with nonnegative weights")
        self.weights = {edge: Fraction(weight) for edge, weight in self.weights.items() if weight}
        self.scoring = scoring
        self.blocks = edge_blocks(len(self.sequences), self.weights)
        self.isolates = set(range(len(self.sequences))) - {row for edge in self.weights for row in edge}

    def support(self, objectives):
        if not objectives or any(len(obj) != len(self.scoring.equal) for obj in objectives):
            raise ValueError("query directions must match the summary dimension")
        summary = (0,) * len(self.scoring.equal)
        alignments = []
        for block in self.blocks:
            rows = tuple(sorted({i for e in block for i in e}))
            value, cols = block_support(self.sequences, rows, {e: self.weights[e] for e in block},
                                        self.scoring, objectives)
            summary = tuple(a + b for a, b in zip(summary, value))
            alignments.append(cols)
        for row in sorted(self.isolates):
            alignments.append(tuple(((row, j),) for j in range(len(self.sequences[row]))))
        return summary, glue(alignments)


def cross(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def convex_hull(points):
    """Counterclockwise hull without duplicate or interior collinear points."""
    points = sorted(set(points))

    def half(traversal):
        chain = []
        for point in traversal:
            while len(chain) >= 2 and cross(chain[-2], chain[-1], point) <= 0:
                chain.pop()
            chain.append(point)
        return chain

    if len(points) < 2:
        return points
    return half(points)[:-1] + half(reversed(points))[:-1]


def planar_hull(oracle, axes):
    """Compute a projected two-coordinate feature hull using support directions."""
    x, y = [tuple(map(Fraction, axis)) for axis in axes]
    dimension = len(oracle.scoring.equal)
    if len(x) != dimension or len(y) != dimension:
        raise ValueError("projection axes must match the summary dimension")
    samples = {}
    queried = {}

    def query(direction):
        # Normalize by a positive factor only, preserving maximizing direction.
        factor = max(map(abs, direction))
        key = tuple(Fraction(k) / factor for k in direction)
        if key not in queried:
            objective = tuple(key[0] * a + key[1] * b for a, b in zip(x, y))
            summary, aln = oracle.support((objective, x, y))
            point = (dot(summary, x), dot(summary, y))
            samples.setdefault(point, aln)
            queried[key] = point
        return queried[key]

    for direction in ((1, 0), (-1, 0), (0, 1), (0, -1)):
        query(direction)
    hull = convex_hull(samples)
    if len(hull) == 2:
        a, b = hull
        query((b[1] - a[1], a[0] - b[0]))
        query((a[1] - b[1], b[0] - a[0]))
        hull = convex_hull(samples)

    while len(hull) > 2:
        for a, b in zip(hull, hull[1:] + hull[:1]):
            normal = (b[1] - a[1], a[0] - b[0])
            point = query(normal)
            if dot(point, normal) > dot(a, normal):
                hull = convex_hull(samples)
                break
        else:
            break
    return [(p, samples[p]) for p in hull], len(queried)
