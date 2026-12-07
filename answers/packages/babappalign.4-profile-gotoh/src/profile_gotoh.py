"""Exact arithmetic reference for fixed embedding profiles and global affine paths."""

from dataclasses import dataclass
from fractions import Fraction

MATCH, LEFT, RIGHT = range(3)
MOVES = ((1, 1), (1, 0), (0, 1))
PREDECESSORS = ((MATCH, LEFT, RIGHT), (MATCH, LEFT), (MATCH, RIGHT))


@dataclass(frozen=True)
class Column:
    total: tuple[Fraction, ...]
    count: int

    def mean(self):
        return tuple(coordinate / self.count for coordinate in self.total)


@dataclass(frozen=True)
class Profile:
    # Rows contain immutable embedding vectors or None (a gap).
    rows: tuple
    columns: tuple[Column, ...]

    @classmethod
    def from_rows(cls, rows):
        rows = tuple(tuple(None if v is None else tuple(map(Fraction, v))
                           for v in row) for row in rows)
        if not rows or any(len(row) != len(rows[0]) for row in rows):
            raise ValueError("expected a nonempty set of rows of equal length")
        dimensions = {len(v) for row in rows for v in row if v is not None}
        if len(dimensions) > 1:
            raise ValueError("all embeddings must have the same dimension")
        columns = []
        for column in zip(*rows):
            filled = [v for v in column if v is not None]
            if not filled:
                raise ValueError("an input column contains gaps only")
            columns.append(Column(tuple(map(sum, zip(*filled))), len(filled)))
        return cls(rows, tuple(columns))

    def confidence(self, column):
        return max(Fraction(self.columns[column].count, len(self.rows)), Fraction(3, 10))


def _solve(m, n, match_score, gap_open, gap_extend):
    """Fixed column scores, with exact unreachable sentinels and stable ties."""
    cells = {(0, 0, MATCH): (Fraction(0), None)}
    for i in range(m + 1):
        for j in range(n + 1):
            for move, (di, dj) in enumerate(MOVES):
                if i < di or j < dj:
                    continue
                choices = []
                for before in PREDECESSORS[move]:
                    prior = cells.get((i - di, j - dj, before))
                    if prior is None:
                        continue
                    if move == MATCH:
                        increment = match_score(i - 1, j - 1)
                    else:
                        increment = gap_extend if before == move else gap_open
                    choices.append((prior[0] + increment, before))
                if choices:
                    cells[i, j, move] = max(choices, key=lambda item: item[0])
    finish = max(
        (move for move in (MATCH, LEFT, RIGHT) if (m, n, move) in cells),
        key=lambda move: cells[m, n, move][0],
    )
    score = cells[m, n, finish][0]
    i, j, move = m, n, finish
    reverse_path = []
    while i or j:
        before = cells[i, j, move][1]
        reverse_path.append(move)
        di, dj = MOVES[move]
        i, j, move = i - di, j - dj, before
    return score, tuple(reversed(reverse_path))


def _matches(path):
    i = j = 0
    for move in path:
        if move == MATCH:
            yield i, j
        di, dj = MOVES[move]
        i, j = i + di, j + dj


def _merge(a, b, path):
    rows = [[] for _ in range(len(a.rows) + len(b.rows))]
    columns = []
    i = j = 0
    for move in path:
        di, dj = MOVES[move]
        left = a.columns[i] if di else None
        right = b.columns[j] if dj else None
        if left is not None and right is not None:
            columns.append(Column(tuple(x + y for x, y in zip(left.total, right.total)),
                                  left.count + right.count))
        else:
            columns.append(left if left is not None else right)
        for out, row in zip(rows[:len(a.rows)], a.rows):
            out.append(row[i] if di else None)
        for out, row in zip(rows[len(a.rows):], b.rows):
            out.append(row[j] if dj else None)
        i, j = i + di, j + dj
    return Profile(tuple(map(tuple, rows)), tuple(columns))


@dataclass(frozen=True)
class Alignment:
    score: Fraction
    path: tuple[int, ...]
    profile: Profile
    score_evaluations: int
    dp_passes: int


def align_profiles(a, b, scorer, gap_open, gap_extend, upper_bound=None):
    """Align two profiles, with an optional per-pair upper bound on the raw scorer.

    The scorer takes two tuples of exact rational coordinates. Its finite output
    is converted to Fraction, as are the gap rewards. If supplied, upper_bound
    is a callable on those same mean vectors and must dominate the scorer on
    every pair. Discovered violations raise ValueError.
    """
    m, n = len(a.columns), len(b.columns)
    if m and n and len(a.columns[0].total) != len(b.columns[0].total):
        raise ValueError("profile dimensions differ")
    a_mean = [column.mean() for column in a.columns]
    b_mean = [column.mean() for column in b.columns]
    a_conf = [a.confidence(i) for i in range(m)]
    b_conf = [b.confidence(j) for j in range(n)]
    gap_open, gap_extend = Fraction(gap_open), Fraction(gap_extend)

    def scaled(function, i, j):
        return a_conf[i] * b_conf[j] * Fraction(function(a_mean[i], b_mean[j]))

    known = {}
    passes = 1
    if upper_bound is None:
        known = {(i, j): scaled(scorer, i, j) for i in range(m) for j in range(n)}
        score, path = _solve(m, n, lambda i, j: known[i, j], gap_open, gap_extend)
    else:
        upper = {(i, j): scaled(upper_bound, i, j) for i in range(m) for j in range(n)}
        while True:
            score, path = _solve(m, n, lambda i, j: upper[i, j], gap_open, gap_extend)
            correction = Fraction(0)
            for i, j in _matches(path):
                if (i, j) in known:
                    continue
                true_score = scaled(scorer, i, j)
                if true_score > upper[i, j]:
                    raise ValueError(f"bound violation on column pair {(i, j)}")
                known[i, j] = true_score
                correction += upper[i, j] - true_score
                upper[i, j] = true_score
            if correction == 0:
                break
            passes += 1

    return Alignment(score, path, _merge(a, b, path), len(known), passes)


def final_layer_upper(scale, shift, hidden_weights, hidden_bias, output_weights, output_bias):
    """Rational bound for the real-valued LayerNorm/GELU/two-affine-layer tail.

    Use a separate outward rounding allowance when bounding a floating-point
    implementation of the evaluator.
    """
    scale, shift = tuple(map(Fraction, scale)), tuple(map(Fraction, shift))
    weights = tuple(tuple(map(Fraction, row)) for row in hidden_weights)
    bias = tuple(map(Fraction, hidden_bias))
    output = tuple(map(Fraction, output_weights))
    h = len(scale)
    if h == 0 or len(shift) != h or any(len(row) != h for row in weights):
        raise ValueError("incompatible LayerNorm and hidden layer dimensions")
    if len(weights) != len(bias) or len(weights) != len(output):
        raise ValueError("incompatible output layer dimensions")
    center = Fraction(output_bias) + sum(w * b for w, b in zip(output, bias))
    coefficients = [sum(w * row[i] for w, row in zip(output, weights)) for i in range(h)]
    # h - 1 bounds sqrt(h - 1) and keeps the certificate rational.
    radius = sum(abs(c) * ((h - 1) * abs(g) + abs(s))
                 for c, g, s in zip(coefficients, scale, shift))
    return center + radius
