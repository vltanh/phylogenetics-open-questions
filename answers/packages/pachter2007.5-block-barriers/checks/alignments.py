"""Small AMAP block edit graphs, exact gains and articulation-row gluing."""

from fractions import Fraction
from itertools import combinations

from barriers import Factor


def subsets(items):
    for size in range(1, len(items) + 1):
        yield from combinations(items, size)


def displayed_rows(display):
    return frozenset(row for column in display for row, _ in column)


def project(display, rows):
    return tuple(filtered for column in display
                 if (filtered := tuple(residue for residue in column if residue[0] in rows)))


def glue(left, right):
    """Preserve both input displays when they share at most one row."""
    shared = displayed_rows(left) & displayed_rows(right)
    if not shared:
        return left + right
    if len(shared) != 1:
        raise ValueError("Display gluing requires at most one shared row.")
    anchor = next(iter(shared))
    left_anchors = [(i, next(r for r in col if r[0] == anchor))
                    for i, col in enumerate(left) if any(r[0] == anchor for r in col)]
    right_anchors = [(i, next(r for r in col if r[0] == anchor))
                     for i, col in enumerate(right) if any(r[0] == anchor for r in col)]
    merged = []
    a = b = 0
    for (i, residue), (j, other) in zip(left_anchors, right_anchors, strict=True):
        if residue != other:
            raise ValueError("Shared row residues must agree.")
        merged.extend(left[a:i])
        merged.extend(right[b:j])
        merged.append(tuple(sorted(set(left[i]) | set(right[j]))))
        a, b = i + 1, j + 1
    merged.extend(left[a:])
    merged.extend(right[b:])
    return tuple(merged)


def display_states(lengths, rows):
    """Enumerate all valid ordered displays on the specified rows."""
    cursor = [0] * len(lengths)

    def extend():
        available = [row for row in rows if cursor[row] < lengths[row]]
        if not available:
            yield ()
        for chosen in subsets(available):
            column = tuple((row, cursor[row]) for row in chosen)
            for row in chosen:
                cursor[row] += 1
            for suffix in extend():
                yield (column,) + suffix
            for row in chosen:
                cursor[row] -= 1

    yield from extend()


def display_neighbors(display):
    for i, column in enumerate(display):
        for first in subsets(column):
            if len(first) == len(column):
                continue
            second = tuple(residue for residue in column if residue not in first)
            yield display[:i] + (first, second) + display[i + 1:]
        if i + 1 < len(display):
            following = display[i + 1]
            rows = {row for row, _ in column}
            if all(row not in rows for row, _ in following):
                merged = tuple(sorted(column + following))
                yield display[:i] + (merged,) + display[i + 2:]
                yield display[:i] + (following, column) + display[i + 2:]


def alignment_score(display, gains):
    return sum(gains.get((a, b), 0) for col in display for a, b in combinations(col, 2))


def posterior_gains(table, first, second, gamma):
    """Convert a pair match-posterior array to exact signed thesis gains."""
    height = len(table)
    width = len(table[0])
    left_gap = [1 - sum(row) for row in table]
    right_gap = [1 - sum(table[i][j] for i in range(height)) for j in range(width)]
    return {((first, i), (second, j)): 2 * table[i][j] - gamma * (left_gap[i] + right_gap[j])
            for i in range(height) for j in range(width)}


def make_block_problem(lengths, blocks, gains):
    """Build explicit scores and moves from ordered row blocks and signed residue-pair gains."""
    seen = set()
    row_sets = [frozenset(block) for block in blocks]
    for rows in row_sets:
        if len(rows & seen) > 1:
            raise ValueError("Order blocks so each intersects its predecessors in at most one row.")
        seen.update(rows)
    if seen != set(range(len(lengths))):
        raise ValueError("Include every row, using singleton blocks for isolated rows.")
    if any(a >= b or not any(a in rows and b in rows for rows in row_sets)
           for (a, _), (b, _) in gains):
        raise ValueError("Each supplied scored pair must be in a block with its rows in sorted order.")

    factors, displays = [], []
    for rows in row_sets:
        states = tuple(display_states(lengths, sorted(rows)))
        ids = {display: v for v, display in enumerate(states)}
        edges = tuple(tuple(sorted({ids[other] for other in display_neighbors(display)}))
                      for display in states)
        scores = tuple(Fraction(alignment_score(display, gains)) for display in states)
        factors.append(Factor(scores, edges))
        displays.append(states)
    return tuple(factors), tuple(displays)


def lift(displays, state):
    current = ()
    for block, v in zip(displays, state, strict=True):
        current = glue(current, block[v])
    return current
