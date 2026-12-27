"""Count decorated core maps by refining singleton and pair cells and solving parity equations."""

from collections import defaultdict


def refine(left, right, tags):
    """Split by all ordered incidences into each matched cell of size at most two."""
    cells = []
    where = ({}, {})
    index = {}
    for side in (0, 1):
        for v, key in tags[side].items():
            k = index.setdefault(key, len(cells))
            if k == len(cells):
                cells.append(({}, {}))
            cells[k][side][v] = None
            where[side][v] = k
    todo = []
    for k, (a, b) in enumerate(cells):
        if len(a) != len(b):
            return None
        if len(a) <= 2:
            todo.append(k)
    while todo:
        i = todo.pop()
        affected = defaultdict(lambda: ({}, {}))
        for side, core in enumerate((left, right)):
            hits = defaultdict(list)
            for u in cells[i][side]:
                for v, weight in core.rows[u].items():
                    hits[v].append(weight)
            for v, weights in hits.items():
                affected[where[side][v]][side][v] = tuple(sorted(weights))
        for k, (a, b) in affected.items():
            if len(a) != len(b):
                return None
            buckets = defaultdict(lambda: ({}, {}))
            for side, hits in enumerate((a, b)):
                for v, key in hits.items():
                    buckets[key][side][v] = None
            if any(len(x) != len(y) for x, y in buckets.values()):
                return None
            if len(a) == len(cells[k][0]):
                if len(buckets) == 1:
                    continue
                cells[k] = buckets.popitem()[1]
            else:
                for side, hits in enumerate((a, b)):
                    for v in hits:
                        del cells[k][side][v]
            if len(cells[k][0]) <= 2:
                todo.append(k)
            for block in buckets.values():
                j = len(cells)
                cells.append(block)
                for side in (0, 1):
                    for v in block[side]:
                        where[side][v] = j
                if len(block[0]) <= 2:
                    todo.append(j)
    return cells, where


def branch(left, cells, where):
    """Find a pair at the entrance to an unresolved cell, or certify width two."""
    size = [len(x) for x, _ in cells]
    if max(size, default=0) <= 2:
        return None
    for i, (part, _) in enumerate(cells):
        if size[i] != 2:
            continue
        for u in part:
            if not left.colours[u][1] and all(size[where[v]] > 2 for v in left.rows[u]):
                continue
            for v in left.rows[u]:
                wide = where[v]
                if size[wide] > 2:
                    return i, wide
    raise ValueError("Every component needs a boundary attachment of support degree at most two")


def matrix(rows, src, dst):
    a, b = src[0], src[-1]
    x, y = dst[0], dst[-1]
    return rows[a].get(x), rows[a].get(y), rows[b].get(x), rows[b].get(y)


def orientations(left, right, cells, where, decision):
    """A possible local translation set is a coset in the binary plane."""
    slots = [list(zip(*(tuple(part) for part in cell))) for cell in cells]
    moves = [[] for _ in range(len(cells) + 1)]
    ground = len(cells)

    def link(i, j, parity):
        moves[i].append((j, parity))
        moves[j].append((i, parity))

    for i, block in enumerate(slots):
        if len(block) == 1:
            link(i, ground, 0)
    support = {(where[side][u], where[side][v])
               for side, core in enumerate((left, right)) for u, row in core.rows.items()
               for v in row if where[side][u] <= where[side][v]}
    for i, j in support:
        a, b = (matrix(core.rows, tuple(s[side] for s in slots[i]),
                       tuple(s[side] for s in slots[j]))
                for side, core in enumerate((left, right)))
        options = [x for x in range(4) if all(a[t] == b[t ^ x] for t in range(4))]
        if not options:
            return 0
        if len(options) == 4:
            continue
        p = options[0]
        change = p ^ options[-1]
        if change & 2 == 0:
            link(i, ground, p >> 1)
        if change & 1 == 0:
            link(j, ground, p & 1)
        if change == 3:
            link(i, j, (p >> 1) ^ (p & 1))

    value = [None] * len(moves)
    exponent = 0
    for start in range(ground, -1, -1):
        if value[start] is not None:
            continue
        exponent += start != ground
        value[start] = 0
        todo = [start]
        for i in todo:
            for j, parity in moves[i]:
                x = value[i] ^ parity
                if value[j] is None:
                    value[j] = x
                    todo.append(j)
                elif value[j] != x:
                    return 0
    return 1 if decision else 1 << exponent


def pair_count(left, right, decision=False, *, cutoff=None, trace=None):
    """Return the exact count, or None if the initial unresolved size exceeds cutoff."""
    stack = [(left.colours, right.colours)]
    total = 0
    while stack:
        data = refine(left, right, stack.pop())
        if data is None:
            continue
        cells, where = data
        w = sum(len(a) for a, _ in cells if len(a) > 2)
        if cutoff is not None and w > cutoff:
            return None
        choice = branch(left, cells, where[0])
        if choice is None:
            result = orientations(left, right, cells, where, decision)
            if trace is not None:
                trace.append((w, 0, 0))
            if decision and result:
                return 1
            total += result
            continue
        i, j = choice
        x = next(iter(cells[i][0]))

        def degree(core, u, side):
            return sum(where[side][v] == j for v in core.rows[u])

        images = [y for y in cells[i][1] if degree(left, x, 0) == degree(right, y, 1)]
        if trace is not None:
            trace.append((w, len(cells[j][0]), len(images)))
        for y in images:
            updated = (where[0].copy(), where[1].copy())
            updated[0][x] = updated[1][y] = len(cells)
            stack.append(updated)
    return total
