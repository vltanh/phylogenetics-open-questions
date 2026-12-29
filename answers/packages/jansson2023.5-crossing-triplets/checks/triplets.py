"""Exact rooted triplet profiles. Leaves 0..n-1 precede internal vertices in postorder."""

from collections import deque


class Tree:
    def __init__(self, children, n):
        if not isinstance(n, int) or n < 1 or len(children) < n:
            raise ValueError("A rooted tree has a nonempty taxon set.")
        seen = [False] * len(children)
        for vertex, kids in enumerate(children):
            if (vertex < n and kids) or (vertex >= n and len(kids) < 2):
                raise ValueError(
                    "List the leaves first and give each internal vertex at least two children."
                )
            for child in kids:
                if not isinstance(child, int) or not 0 <= child < vertex or seen[child]:
                    raise ValueError(
                        "Each child must occur once and precede its parent."
                    )
                seen[child] = True
        if not all(seen[:-1]):
            raise ValueError("The last vertex must be the unique root.")
        self.children = children
        self.n = n
        size = len(children)
        self.root = size - 1
        self.parent = [-1] * size
        self.left = [0] * size
        self.right = [0] * size
        self.depth = [0] * size
        self.first = [0] * size
        self.euler = []
        stack = [(self.root, False)]
        leaf_count = 0
        while stack:
            u, revisit = stack.pop()
            if revisit:
                self.euler.append(u)
                self.right[u] = leaf_count
                continue
            self.left[u] = leaf_count
            self.first[u] = len(self.euler)
            self.euler.append(u)
            if not children[u]:
                leaf_count += 1
                self.right[u] = leaf_count
            for child in reversed(children[u]):
                self.parent[child] = u
                self.depth[child] = self.depth[u] + 1
                stack.append((u, True))
                stack.append((child, False))
        self.rmq = EulerRMQ([self.depth[u] for u in self.euler])

    def below(self, u, v):
        return self.left[v] <= self.left[u] and self.right[u] <= self.right[v]

    def lca(self, u, v):
        i, j = self.first[u], self.first[v]
        return self.euler[self.rmq.query(min(i, j), max(i, j))]

    def covers_in(self, other):
        cover = list(range(self.n))
        for children in self.children[self.n :]:
            vertex = cover[children[0]]
            for child in children[1:]:
                vertex = other.lca(vertex, cover[child])
            cover.append(vertex)
        return cover

    def moments(self, weights):
        result = [(w, w * w) for w in weights]
        for children in self.children[self.n :]:
            result.append(tuple(sum(result[a][j] for a in children) for j in (0, 1)))
        return result


class EulerRMQ:
    """Constant-time RMQ on unit-step Euler depths with linear preprocessing."""

    def __init__(self, values):
        self.values = values
        width = max(1, (len(values).bit_length() - 1) // 2)
        self.width = width
        shapes = [None] * (1 << (width - 1))
        self.tables = []
        minima = []
        for start in range(0, len(values), width):
            end = min(start + width, len(values))
            mask = 0
            for i in range(start + 1, end):
                if values[i] > values[i - 1]:
                    mask |= 1 << (i - start - 1)
            if shapes[mask] is None:
                depths = [0]
                for i in range(width - 1):
                    depths.append(depths[-1] + (1 if mask & (1 << i) else -1))
                rows = []
                for left in range(width):
                    best = left
                    row = []
                    for right in range(left, width):
                        if depths[right] < depths[best]:
                            best = right
                        row.append(best)
                    rows.append(row)
                shapes[mask] = rows
            self.tables.append(shapes[mask])
            minima.append(start + shapes[mask][0][end - start - 1])
        self.levels = [minima]
        span = 1
        while 2 * span <= len(minima):
            prev = self.levels[-1]
            self.levels.append(
                [self.best(prev[i], prev[i + span]) for i in range(len(prev) - span)]
            )
            span *= 2

    def best(self, a, b):
        return a if self.values[a] <= self.values[b] else b

    def query(self, i, j):
        width = self.width
        a, x = divmod(i, width)
        b, y = divmod(j, width)
        if a == b:
            return a * width + self.tables[a][x][y - x]
        left = a * width + self.tables[a][x][width - 1 - x]
        right = b * width + self.tables[b][0][y]
        best = self.best(left, right)
        if a + 1 < b:
            level = (b - a - 1).bit_length() - 1
            row = self.levels[level]
            best = self.best(best, self.best(row[a + 1], row[b - (1 << level)]))
        return best


def crossing_moments(first, second, cover, back, moments):
    """Augment Lafond's incompatibility graph with additive intersection moments."""
    rows = [[] for _ in first.children]
    size = len(second.children)
    path_stamp = [-1] * size
    cross_stamp = [-1] * size
    full = [[0, 0] for _ in range(size)]
    partial = [[0, 0] for _ in range(size)]
    child_count = [0] * size
    for u in range(first.n, len(rows)):
        top = cover[u]
        paths = []
        candidates = []

        def mark_cross(v, u=u, top=top, candidates=candidates):
            if (
                cross_stamp[v] != u
                and second.below(v, top)
                and v != top
                and not first.below(back[v], u)
            ):
                cross_stamp[v] = u
                partial[v] = [0, 0]
                candidates.append(v)

        for child in first.children[u]:
            for v, w, w2 in rows[child]:
                mark_cross(v)
                if cross_stamp[v] == u:
                    partial[v][0] += w
                    partial[v][1] += w2
            start = cover[child]
            if start == top:
                continue
            v = start
            while v != top and path_stamp[v] != u:
                path_stamp[v] = u
                paths.append(v)
                full[v] = [0, 0]
                child_count[v] = 0
                mark_cross(v)
                v = second.parent[v]
            full[start][0] += moments[child][0]
            full[start][1] += moments[child][1]
        for v in paths:
            p = second.parent[v]
            if p != top:
                child_count[p] += 1
        queue = deque(v for v in paths if child_count[v] == 0)
        while queue:
            v = queue.popleft()
            p = second.parent[v]
            if p != top:
                full[p][0] += full[v][0]
                full[p][1] += full[v][1]
                child_count[p] -= 1
                if not child_count[p]:
                    queue.append(p)
        for v in candidates:
            w, w2 = partial[v]
            if path_stamp[v] == u:
                w += full[v][0]
                w2 += full[v][1]
            rows[u].append((v, w, w2))
    return rows


def pair(moment):
    total, square_sum = moment
    twice = total * total - square_sum
    return twice // 2 if isinstance(twice, int) else twice / 2


def profile(first, second, weights=None):
    """Return (same resolved, different resolved, first-only, second-only, both fan), K."""
    n = first.n
    if second.n != n or (weights is not None and len(weights) != n):
        raise ValueError("Trees and weights must use the same taxon set")
    if weights is None:
        weights = [1] * n
    mass1 = first.moments(weights)
    mass2 = second.moments(weights)
    cover = first.covers_in(second)
    back = second.covers_in(first)
    rows = crossing_moments(first, second, cover, back, mass1)
    queries = [[] for _ in first.children]
    answers = []

    def ask(u, v):
        index = len(answers)
        answers.append(None)
        queries[u].append((v, index))
        return index

    nested = []
    common = []
    crosses = []

    def add_nested(tree, other, masses, covers, backwards):
        for u in range(n, tree.root):
            p = tree.parent[u]
            v = covers[u]
            index = ask(v, p) if backwards else ask(p, v)
            nested.append((pair(masses[u]), masses[p][0], index))
            if (
                not backwards
                and back[v] == u
                and mass_size(tree, u) == mass_size(other, v)
            ):
                common.append((pair(masses[u]), masses[u][0], ask(p, other.parent[v])))

    add_nested(first, second, mass1, cover, False)
    add_nested(second, first, mass2, back, True)
    for u, neighbors in enumerate(rows):
        p = first.parent[u]
        for v, w, s in neighbors:
            q = second.parent[v]
            crosses.append((w, pair((w, s)), ask(p, q), ask(u, q), ask(p, v)))
    temp = [None] * len(second.children)
    for u, requests in enumerate(queries):
        for v, w, s in rows[u]:
            temp[v] = (u, w)
        for v, index in requests:
            if second.below(cover[u], v):
                answers[index] = mass1[u][0]
            elif first.below(back[v], u):
                answers[index] = mass2[v][0]
            elif temp[v] is not None and temp[v][0] == u:
                answers[index] = temp[v][1]
            else:
                answers[index] = 0
    same = sum(p * (total - answers[i]) for p, total, i in nested)
    same -= sum(p * (answers[i] - total) for p, total, i in common)
    conflict = 0
    for w, p, pq, uq, pv in crosses:
        same += p * (answers[pq] - answers[uq] - answers[pv] + w)
        conflict += w * (answers[uq] - w) * (answers[pv] - w)

    def resolved(tree, masses):
        return sum(
            pair(masses[u]) * (masses[tree.parent[u]][0] - masses[u][0])
            for u in range(n, tree.root)
        )

    one = resolved(first, mass1) - same - conflict
    two = resolved(second, mass2) - same - conflict
    e1 = e2 = e3 = 0
    for w in weights:
        e3 += w * e2
        e2 += w * e1
        e1 += w
    return (same, conflict, one, two, e3 - same - conflict - one - two), len(crosses)


def mass_size(tree, u):
    return tree.right[u] - tree.left[u]


def _endpoints(tree, order):
    """Compute the fine and coarse left endpoints at adjacent-leaf boundaries."""
    n = tree.n
    size = len(tree.children)
    low, high = [n] * size, [0] * size
    for j, leaf in enumerate(order):
        if not 0 <= leaf < n or low[leaf] != n:
            raise ValueError("Expected a permutation of the common taxon indices")
        low[leaf], high[leaf] = j, j + 1
    for u in range(n, size):
        low[u] = min(low[c] for c in tree.children[u])
        high[u] = max(high[c] for c in tree.children[u])
        if high[u] - low[u] != mass_size(tree, u):
            raise ValueError("A clade is not an interval of the supplied order")
    fine, coarse = [0] * n, [0] * n
    for u in range(tree.root):
        p = tree.parent[u]
        j = high[u]
        if j < high[p]:
            fine[j], coarse[j] = low[u], low[p]
    return fine, coarse


def _sweep(weights, first, second):
    """Sum w[z] times the pair mass in the common refinement on [0,z)."""
    n = len(weights)
    prefix = [0]
    for w in weights:
        prefix.append(prefix[-1] + w)
    stacks = [[], []]
    count = [2] * n
    prev = [j - 1 for j in range(n)]
    succ = [j + 1 for j in range(n)]
    pairs = total = 0
    for z, w in enumerate(weights):
        # Boundary z is the right sentinel during deletion, then a new cut.
        for ends, stack in zip((first, second), stacks, strict=True):
            while stack and stack[-1] > ends[z]:
                j = stack.pop()
                count[j] -= 1
                if count[j] == 0:
                    left, right = prev[j], succ[j]
                    pairs += (prefix[j] - prefix[left]) * (prefix[right] - prefix[j])
                    succ[left], prev[right] = right, left
            stack.append(z)
        total += w * pairs
    return total


def ordered_profile(first, second, order, weights=None):
    """Compute the weighted profile in linear time for a supplied common leaf order."""
    n = first.n
    order = tuple(order)
    if second.n != n or len(order) != n or (weights is not None and len(weights) != n):
        raise ValueError("Trees, order and weights must use the same taxon set")
    if weights is None:
        weights = [1] * n
    f, c = _endpoints(first, order)
    g, d = _endpoints(second, order)
    w = [weights[i] for i in order]
    reverse = order[::-1]
    r, _ = _endpoints(first, reverse)
    s, _ = _endpoints(second, reverse)
    all_left = [0] * n
    same = _sweep(w, f, g) + _sweep(w[::-1], r, s)
    left1, left2 = _sweep(w, f, f), _sweep(w, g, g)
    conflict = left1 - _sweep(w, f, d) + left2 - _sweep(w, g, c)
    one = left1 + _sweep(w[::-1], r, r) - same - conflict
    two = left2 + _sweep(w[::-1], s, s) - same - conflict
    total = _sweep(w, all_left, all_left)
    return same, conflict, one, two, total - same - conflict - one - two
