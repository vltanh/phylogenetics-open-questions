"""Multiple binary agreement forests with integer labels 0 through n-1."""
from itertools import chain


def leaves(tree):
    stack = [tree]
    while stack:
        t = stack.pop()
        if type(t) is int:
            yield t
        else:
            a, b = t
            stack.extend((a, b))


def fold(tree, visit):
    """Combine child results in postorder without relying on the Python call stack."""
    work, results = [(tree, False)], []
    while work:
        t, returning = work.pop()
        if type(t) is int:
            results.append(visit(t, None, None))
        elif returning:
            right = results.pop()
            results.append(visit(t, results.pop(), right))
        else:
            work.extend(((t, True), (t[1], False), (t[0], False)))
    return results[0]


def refine(old, row):
    """Number the nonempty intersections in time linear in the label universe."""
    buckets = [[] for _ in old]
    for x, j in enumerate(old):
        if j >= 0:
            buckets[j].append(x)
    result = [-1] * len(old)
    mark = [-1] * len(old)
    code = [-1] * len(old)
    fresh = 0
    for j, part in enumerate(buckets):
        for x in part:
            r = row[x]
            if mark[r] != j:
                mark[r], code[r] = j, fresh
                fresh += 1
            result[x] = code[r]
    return result


class Conflict(Exception):
    pass


def restrictions(forest, color, sizes):
    """Each edge may carry at most one unfinished group."""
    pieces = [None] * len(sizes)

    def visit(t, left, right):
        if type(t) is int:
            j = color[t]
            if j < 0:
                return None
            count, part = 1, t
        else:
            if left is None or right is None:
                return right if left is None else left
            j, l, a = left
            k, r, b = right
            if j != k:
                raise Conflict(t, j, k)
            count, part = l + r, (a, b)
        if count < sizes[j]:
            return j, count, part
        pieces[j] = part
        return None

    for t in forest:
        if fold(t, visit) is not None:
            raise ValueError("group crosses components")
    return pieces


def parents(row, n, rooted, anchor):
    """Return parent pointers and sibling pairs in bottom-up order."""
    adj = [[] for _ in range(n)]
    parent = [-1] * n
    pairs = []

    def graph(t, a, b):
        if type(t) is int:
            return t
        v = len(adj)
        adj.append([a, b])
        adj[a].append(v)
        adj[b].append(v)
        parent.append(-1)
        return v

    def orient(v, p):
        stack, order = [(v, p)], []
        while stack:
            u, up = stack.pop()
            children = [z for z in adj[u] if z != up]
            if children:
                a, b = children
                order.append((a, b, u))
                parent[a] = parent[b] = u
                stack.extend(((a, u), (b, u)))
        pairs.extend(reversed(order))

    for j, t in enumerate(row):
        if type(t) is int:
            continue
        root = fold(t, graph)
        if rooted:
            orient(root, -1)
        else:
            a, b = adj[root]
            adj[a].remove(root)
            adj[b].remove(root)
            adj[a].append(b)
            adj[b].append(a)
            x = anchor[j]
            orient(adj[x][0], x)
    return parent, pairs


def reduce(rows, color, rooted):
    """Contract common cherries up to a disagreement."""
    n = len(color)
    anchor = [-1] * len(rows[0])
    for x, j in enumerate(color):
        if j >= 0:
            anchor[j] = x
    info = [parents(row, n, rooted, anchor) for row in rows]
    first, pairs = info[0]
    label = list(range(len(first)))
    heads = [list(range(n)) for _ in rows]
    log = []
    for u, v, p in pairs:
        a, b = label[u], label[v]
        if any(up[h[a]] != up[h[b]] for (up, _), h in zip(info, heads)):
            return log, (a, b)
        for (up, _), h in zip(info, heads):
            h[a] = up[h[a]]
        log.append((a, b))
        color[b] = -1
        label[p] = a
    return log, None


def hanging(t, a, b, n):
    """The zero identifier represents the route toward the top bracket."""
    arm = [0] * (n + 1)
    fresh = 0

    def visit(s, l, r):
        nonlocal fresh
        if type(s) is int:
            return 1 if s == a else 2 if s == b else 0
        if (l | r) in (1, 2):
            fresh += 1
            for x in leaves(s[0] if r else s[1]):
                arm[x] = fresh
        return l | r

    fold(t, visit)
    return arm


def options(rows, color, cherry, rooted, remaining):
    a, b = cherry
    g = color[a]
    n = len(color)
    cells = [0 if j == g and x not in cherry else -1 for x, j in enumerate(color)]
    cells.append(0 if rooted else -1)
    for row in rows:
        cells = refine(cells, hanging(row[g], a, b, n))
    t = 1 + max(cells)
    assert t >= 2
    fresh = len(rows[0])
    for x in ((a,) if t == 2 else (a, b)):
        out = color.copy()
        out[x] = fresh
        yield out
    if t - 1 > remaining:
        return
    for chosen in ((cells[n],) if rooted else range(t)):
        out = color.copy()
        for x in range(n):
            c = cells[x]
            if c >= 0 and c != chosen:
                out[x] = fresh + c - int(c > chosen)
        yield out


def minimum(collection, limit, rooted=False):
    """Return a minimum agreement partition under an order bound, or None."""
    if not collection or not collection[0]:
        raise ValueError("empty input")
    n = sum(1 for _ in chain.from_iterable(map(leaves, collection[0])))
    initial = [0] * n
    for forest in collection:
        row = [-1] * n
        for i, t in enumerate(forest):
            for x in leaves(t):
                if not 0 <= x < n or row[x] >= 0:
                    raise ValueError("expected labels 0 through n-1 exactly once")
                row[x] = i
        if -1 in row:
            raise ValueError("incomplete label set")
        initial = refine(initial, row)

    def search(color):
        order = 1 + max(color)
        if order > limit:
            return None
        sizes = [0] * order
        for j in color:
            if j >= 0:
                sizes[j] += 1
        try:
            rows = [restrictions(f, color, sizes) for f in collection]
        except Conflict as clash:
            if order == limit:
                return None
            tree, j, k = clash.args
            best = None
            for part in (j, k):
                split = color.copy()
                for x in leaves(tree):
                    if color[x] == part:
                        split[x] = order
                sol = yield split
                if sol is not None and (best is None or sol[0] < best[0]):
                    best = sol
            return best

        log, bad = reduce(rows, color, rooted)
        if bad is None:
            best = (order, color)
        elif order == limit:
            return None
        else:
            best = None
            for child in options(rows, color, bad, rooted, limit - order):
                sol = yield child
                if sol is not None and (best is None or sol[0] < best[0]):
                    best = sol
        if best is not None:
            for a, b in reversed(log):
                best[1][b] = best[1][a]
        return best

    # Each suspended search yields a child partition and receives its optimum.
    stack = [search(initial)]
    best = None
    while stack:
        try:
            child = stack[-1].send(best)
        except StopIteration as completed:
            best = completed.value
            stack.pop()
        else:
            stack.append(search(child))
            best = None
    if best is None:
        return None
    answer = [set() for _ in range(best[0])]
    for x, i in enumerate(best[1]):
        answer[i].add(x)
    return list(map(frozenset, answer))
