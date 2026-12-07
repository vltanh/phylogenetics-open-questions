"""Exact compressed MSAS, fixed-skeleton factorization and mixed-cycle search."""
from collections import deque
from functools import lru_cache
from itertools import combinations, product
from math import inf


def pairs(column):
    return (frozenset(pair) for pair in combinations(sorted(column), 2))


class Instance:
    """Segments are (row, position) pairs. Column reward is compressed."""

    def __init__(self, row_lengths, rewards, score=None):
        row_lengths = tuple(tuple(row) for row in row_lengths)
        if any(type(size) is not int or size < 1 for row in row_lengths for size in row):
            raise ValueError("Segment lengths must be positive integers")
        self.rows = tuple(tuple((i, j) for j in range(len(row)))
                          for i, row in enumerate(row_lengths))
        self.length = {(i, j): size for i, row in enumerate(row_lengths)
                       for j, size in enumerate(row)}
        self.rewards = {frozenset(edge): weight for edge, weight in rewards.items()}
        self.score = score if score is not None else self.pair_score
        for edge in self.rewards:
            if len(edge) != 2 or not edge <= self.length.keys():
                raise ValueError("A match must have two known segment endpoints")
            a, b = edge
            if a[0] == b[0] or self.length[a] != self.length[b]:
                raise ValueError("A match must connect equal lengths on distinct rows")

    def pair_score(self, column):
        return sum(self.rewards[e] for e in pairs(column))

    def admissible(self, column, blocked):
        return (bool(column) and column <= self.length.keys()
                and len({i for i, _ in column}) == len(column)
                and all(edge in self.rewards and edge not in blocked for edge in pairs(column)))


def solve(instance, rows=None, blocked=frozenset(), fixed=None, before=None):
    """Lattice DP with optional fixed column blocks and predecessor order."""
    if rows is None:
        rows = instance.rows
    rows = tuple(row for row in rows if row)
    fixed = fixed or {}
    before = before or {}
    owner = {v: (r, p) for r, row in enumerate(rows) for p, v in enumerate(row)}
    end = tuple(map(len, rows))
    start = (0,) * len(rows)
    values = {end: 0}
    choice = {}
    for state in product(*(range(e, -1, -1) for e in end)):
        if state == end:
            continue
        heads = [(r, row[state[r]]) for r, row in enumerate(rows) if state[r] < len(row)]
        best = -inf
        for count in range(1, len(heads) + 1):
            for advance in combinations(heads, count):
                col = frozenset(v for _, v in advance)
                if any(v in fixed and fixed[v] != col for v in col):
                    continue
                if any(state[owner[v][0]] <= owner[v][1] for v in before.get(col, ())):
                    continue
                if not instance.admissible(col, blocked):
                    continue
                following = list(state)
                for r, _ in advance:
                    following[r] += 1
                following = tuple(following)
                if following not in values:
                    continue
                candidate = instance.score(col) + values[following]
                if candidate > best:
                    best = candidate
                    choice[state] = col, following
        if best != -inf:
            values[state] = best
    if start not in values:
        raise ValueError("No feasible alignment")
    out = []
    state = start
    while state != end:
        col, state = choice[state]
        out.append(col)
    return values[start], out


def row_arcs(instance):
    return [(u, v) for row in instance.rows for u, v in zip(row, row[1:])]


def topology(graph):
    """Return (topological order, None) or (None, a simple directed cycle)."""
    indegree = dict.fromkeys(graph, 0)
    for targets in graph.values():
        for v in targets:
            indegree[v] += 1
    queue = deque(u for u, d in indegree.items() if not d)
    order = []
    while queue:
        u = queue.popleft()
        order.append(u)
        for v in graph[u]:
            indegree[v] -= 1
            if not indegree[v]:
                queue.append(v)
    if len(order) == len(graph):
        return order, None
    previous = {v: u for u, targets in graph.items() if indegree[u]
                for v in targets if indegree[v]}
    sequence = []
    mark = {}
    u = next(iter(previous))
    while u not in mark:
        mark[u] = len(sequence)
        sequence.append(u)
        u = previous[u]
    return None, list(reversed(sequence[mark[u]:]))


def quotient(columns, order_edges):
    """Precedence graph with one concrete original-row witness per arc."""
    containing = {piece: cid for cid, col in enumerate(columns) for piece in col}
    graph = {cid: {} for cid in range(len(columns))}
    for u, v in order_edges:
        graph[containing[u]][containing[v]] = (u, v)
    return graph


def descendants(graph, source):
    visited = {source}
    pending = [source]
    while pending:
        for v in graph[pending.pop()]:
            if v not in visited:
                pending.append(v)
                visited.add(v)
    return visited


def strongly_connected(graph):
    """SCCs in topological order, using two iterative searches."""
    reversed_graph = {u: set() for u in graph}
    for u, targets in graph.items():
        for v in targets:
            reversed_graph[v].add(u)
    visited, finish = set(), []
    for root in graph:
        if root in visited:
            continue
        visited.add(root)
        stack = [(root, iter(graph[root]))]
        while stack:
            u, queue = stack[-1]
            v = next(queue, None)
            if v is None:
                stack.pop()
                finish.append(u)
            elif v not in visited:
                visited.add(v)
                stack.append((v, iter(graph[v])))
    visited.clear()
    for root in reversed(finish):
        if root in visited:
            continue
        part = {root}
        visited.add(root)
        pending = [root]
        while pending:
            u = pending.pop()
            added = reversed_graph[u] - visited
            visited.update(added)
            part.update(added)
            pending.extend(added)
        yield part


def singleton_windows(instance, skeleton):
    anchor = {u: j for j, col in enumerate(skeleton) for u in col}
    windows = {}
    for row in instance.rows:
        earliest, latest = 0, len(skeleton)
        for u in row:
            if u in anchor:
                earliest = anchor[u] + 1
            else:
                windows[u] = [earliest, latest]
        for u in reversed(row):
            if u in anchor:
                latest = anchor[u]
            else:
                windows[u][1] = latest
    return windows


def fixed_completion(instance, skeleton, ordered=True):
    """Exactly complete a fixed long partition, with optional column order."""
    skeleton = [frozenset(col) for col in skeleton]
    singletons = [frozenset({v}) for v, size in instance.length.items() if size == 1]
    longs = [v for col in skeleton for v in col]
    expected = {v for v, size in instance.length.items() if size > 1}
    if len(set(longs)) != len(longs) or set(longs) != expected:
        raise ValueError("Skeleton must partition the long segments")
    if any(not col or not instance.admissible(col, frozenset()) for col in skeleton):
        raise ValueError("Every skeleton column must be a nonempty clique")
    columns = skeleton + singletons
    base = quotient(columns, row_arcs(instance))
    if ordered:
        for j in range(len(skeleton) - 1):
            base[j][j + 1] = None
    if topology(base)[1] is not None:
        raise ValueError("Skeleton order is inconsistent with row order")
    available = {next(iter(col)): j for j, col in enumerate(columns) if j >= len(skeleton)}
    windows = singleton_windows(instance, skeleton) if ordered else None
    reach = lru_cache(None)(lambda idx: descendants(base, idx))
    coupling = {u: set(targets) for u, targets in base.items()}
    blocked = set()
    for edge in instance.rewards:
        u, v = edge
        if u not in available or v not in available:
            continue
        a, b = available[u], available[v]
        if ordered:
            lo_u, hi_u = windows[u]
            lo_v, hi_v = windows[v]
            impossible = max(lo_u, lo_v) > min(hi_u, hi_v)
        else:
            impossible = b in reach(a) or a in reach(b)
        if impossible:
            blocked.add(edge)
        else:
            coupling[a].add(b)
            coupling[b].add(a)
    fixed = {u: col for col in skeleton for u in col}
    components = list(strongly_connected(coupling))
    part = {u: i for i, ids in enumerate(components) for j in ids for u in columns[j]}
    local_rows = [{} for _ in components]
    for row_id, row in enumerate(instance.rows):
        for u in row:
            local_rows[part[u]].setdefault(row_id, []).append(u)
    final, total, dimensions = [], 0, []
    for i, ids in enumerate(components):
        dimensions.append(len(local_rows[i]))
        if len(ids) == 1:
            col = columns[next(iter(ids))]
            final.append(col)
            total += instance.score(col)
            continue
        before = {skeleton[j]: [min(skeleton[j - 1])]
                  for j in ids if ordered and 0 < j < len(skeleton) and j - 1 in ids}
        rows = tuple(local_rows[i].values())
        cost, alignment = solve(instance, rows, blocked, fixed, before)
        final.extend(alignment)
        total += cost
    return total, final, dimensions


def class_rows(instance, long):
    return tuple(tuple(v for v in row if (instance.length[v] > 1) == long)
                 for row in instance.rows)


def merge(instance, long_columns, short_columns):
    """Merge two class traces or return forbidden-cycle pair witnesses."""
    columns = long_columns + short_columns
    graph = quotient(columns, row_arcs(instance))
    order, cycle = topology(graph)
    if cycle is None:
        return [columns[j] for j in order], frozenset()
    witnesses = set()
    for previous, here, following in zip(cycle[-1:] + cycle[:-1], cycle,
                                          cycle[1:] + cycle[:1]):
        arrival = graph[previous][here][1]
        departure = graph[here][following][0]
        if arrival != departure:
            witnesses.add(frozenset({arrival, departure}))
    assert witnesses and all(edge in instance.rewards for edge in witnesses)
    return None, frozenset(witnesses)


def hybrid(instance):
    """Search pair exclusions witnessing incompatibility of class optima."""
    longer = class_rows(instance, True)
    shorter = class_rows(instance, False)
    long_edges = frozenset(edge for edge in instance.rewards
                           if all(instance.length[v] > 1 for v in edge))
    short_edges = frozenset(instance.rewards) - long_edges

    @lru_cache(None)
    def one_class(long, excluded):
        return solve(instance, longer if long else shorter, excluded)

    _, seed = one_class(True, frozenset())
    best, best_alignment, _ = fixed_completion(instance, seed, ordered=False)
    pending = [frozenset()]
    seen = set()
    conflicts = 0
    while pending:
        blocked = pending.pop()
        if blocked in seen:
            continue
        seen.add(blocked)
        l_score, l_path = one_class(True, blocked & long_edges)
        s_score, s_path = one_class(False, blocked & short_edges)
        upper = l_score + s_score
        if upper <= best:
            continue
        alignment, cycle_edges = merge(instance, l_path, s_path)
        if alignment is not None:
            best, best_alignment = upper, alignment
            continue
        conflicts += 1
        for edge in sorted(cycle_edges, key=lambda e: tuple(sorted(e))):
            pending.append(blocked | {edge})
    return best, best_alignment, len(seen), conflicts
