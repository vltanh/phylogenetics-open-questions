"""Exact completion under the root-known, single-crossover galled-tree criterion."""

from itertools import combinations, product


REQUIRED = (("0", "1"), ("1", "0"), ("1", "1"))


def components(graph):
    unseen = set(range(len(graph)))
    blocks = []
    while unseen:
        start = min(unseen)
        unseen.remove(start)
        block, stack = [], [start]
        while stack:
            u = stack.pop()
            block.append(u)
            for v in graph[u]:
                if v in unseen:
                    unseen.remove(v)
                    stack.append(v)
        blocks.append(sorted(block))
    return blocks


def can_realize_conflict(rows, i, j):
    """Match each of 01, 10, 11 to a distinct compatible row."""
    candidates = [
        [r for r, row in enumerate(rows) if row[i] in (a, "?") and row[j] in (b, "?")]
        for a, b in REQUIRED
    ]
    used = {}

    def augment(pattern, seen):
        for r in candidates[pattern]:
            if r in seen:
                continue
            seen.add(r)
            if r not in used or augment(used[r], seen):
                used[r] = pattern
                return True
        return False

    return all(augment(p, set()) for p in range(len(REQUIRED)))


def possible_conflicts(rows):
    graph = [set() for _ in rows[0]]
    for i, j in combinations(range(len(graph)), 2):
        if can_realize_conflict(rows, i, j):
            graph[i].add(j)
            graph[j].add(i)
    return graph


def complete_cost(rows):
    """Song's complete-data root-known criterion and the reduced gall count.

    Rows must be complete and already normalized to an all-zero root.
    """
    graph = [set() for _ in rows[0]]
    patterns = {}
    for i, j in combinations(range(len(graph)), 2):
        classes = {pattern: set() for pattern in REQUIRED}
        for r, row in enumerate(rows):
            pair = row[i], row[j]
            if pair in classes:
                classes[pair].add(r)
        if all(classes.values()):
            graph[i].add(j)
            graph[j].add(i)
            patterns[i, j] = {frozenset(member) for member in classes.values()}

    galls = 0
    for block in components(graph):
        if len(block) < 2:
            continue
        edges = [(i, j) for i in block for j in graph[i] if i < j]
        if max(i for i, _ in edges) >= min(j for _, j in edges):
            return None
        common = patterns[edges[0]].copy()
        for edge in edges[1:]:
            common.intersection_update(patterns[edge])
        if not common:
            return None
        galls += 1
    return galls


def extends(longer, shorter):
    return all(b == "?" or a == b for a, b in zip(longer, shorter))


def maximal_rows(rows):
    distinct = tuple(dict.fromkeys(rows))
    core = [r for r in distinct if not any(s != r and extends(s, r) for s in distinct)]
    representative = [next(i for i, s in enumerate(core) if extends(s, r)) for r in rows]
    return core, representative


def choices(rows):
    unknowns = [(i, j) for i, row in enumerate(rows) for j, c in enumerate(row) if c == "?"]
    fill = [list(row) for row in rows]
    for bits in product("01", repeat=len(unknowns)):
        for (i, j), bit in zip(unknowns, bits):
            fill[i][j] = bit
        yield ["".join(row) for row in fill]


def compress_runs(rows):
    """Merge consecutive sites whenever a retained site extends its neighbor."""
    runs = []
    for j, column in enumerate(zip(*rows)):
        leader, size = j, 1
        while runs:
            previous, index, count = runs[-1]
            if extends(previous, column):
                runs[-1] = previous, index, count + size
                break
            if not extends(column, previous):
                runs.append((column, leader, size))
                break
            runs.pop()
            size += count
        else:
            runs.append((column, leader, size))
    expand = [i for i, (_, _, size) in enumerate(runs) for _ in range(size)]
    return ["".join(row[j] for _, j, _ in runs) for row in rows], expand


def normalize(rows, root):
    return [
        "".join(
            bit if bit == "?" or a == "0" else ("0" if bit == "1" else "1")
            for bit, a in zip(row, root)
        )
        for row in rows
    ]


def solve(partial_rows, root=None):
    """Return (gall count, completed rows), or None when no galled completion exists."""
    rows = tuple(partial_rows)
    if not rows:
        raise ValueError("Provide at least one partial row")
    m = len(rows[0])
    if root is None:
        root = "0" * m
    if len(root) != m or set(root) - {"0", "1"}:
        raise ValueError("The root must be a fully specified binary row of the given width")
    if any(len(row) != m or set(row) - {"0", "1", "?"} for row in rows):
        raise ValueError("Input rows must have equal width and use 0, 1, or ?")

    compressed, expand = compress_runs(normalize(rows, root))
    filled = [list(row) for row in compressed]
    value = 0
    for columns in components(possible_conflicts(compressed)):
        local = ["".join(row[j] for j in columns) for row in compressed]
        core, representative = maximal_rows(local)
        best, completed_core = None, None
        for filling in choices(core):
            cost = complete_cost(filling)
            if cost is not None and (best is None or cost < best):
                best, completed_core = cost, filling
                if best == 0:
                    break
        if best is None:
            return None
        value += best
        for i, target in enumerate(filled):
            for j, bit in zip(columns, completed_core[representative[i]]):
                target[j] = bit
    return value, normalize(["".join(row[j] for j in expand) for row in filled], root)


def star_matrix(n, arcs):
    """Return the reduction instance for a nonempty loopless digraph on range(n)."""
    edges = frozenset(arcs)
    if n < 1 or any(i == j or min(i, j) < 0 or max(i, j) >= n for i, j in edges):
        raise ValueError("Expected a nonempty loopless digraph")
    rows = ["0" * (n + 1)]
    for y in range(n):
        rows.append("".join("1" if x == y else "0" if (x, y) in edges else "?"
                            for x in range(n)) + "0")
    for y in range(n):
        for b in "01":
            rows.append("?" * y + b + "?" * (n - y - 1) + "1")
    return rows


def from_ranking(color, ranks):
    """Place the data on nested supports and the arm rows in opposite classes."""
    n = len(color)
    if not n or len(ranks) != n or set(color) - {0, 1}:
        raise ValueError("Expected a binary coloring and a rank at each vertex")
    rows = ["0" * (n + 1)]
    for y in range(n):
        rows.append("".join("1" if color[x] == color[y] and ranks[y] <= ranks[x] else "0"
                            for x in range(n)) + "0")
    for y in range(n):
        for b in (0, 1):
            rows.append("".join("1" if (b == color[y]) == bool(v) else "0" for v in color)
                        + "1")
    return rows
