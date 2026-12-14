"""Exact SPR and TBR descent for squared unit-edge path difference.

The input is an unrooted binary tree with taxa 0,...,n-1 and internal
vertices numbered from n, represented by sets of neighbours. Use exact
weights, e.g. integers or fractions. The positive weight W and matrix A
of weighted distance sums determine the score up to a common constant.
"""


def pair(u, v):
    return (u, v) if u < v else (v, u)


def link(tree, u, v):
    tree.setdefault(u, set()).add(v)
    tree.setdefault(v, set()).add(u)


def unlink(tree, u, v):
    tree[u].remove(v)
    tree[v].remove(u)


def edges(tree):
    return [(u, v) for u in tree for v in tree[u] if u < v]


def rooted(tree, root):
    order = [root]
    parent = {root: None}
    depth = {root: 0}
    for u in order:
        for v in tree[u]:
            if v != parent[u]:
                parent[v] = u
                depth[v] = depth[u] + 1
                order.append(v)
    return order, parent, depth


def distances(tree, n):
    out = {}
    for i in range(n):
        depth = rooted(tree, i)[2]
        for j in range(i + 1, n):
            out[i, j] = depth[j]
    return out


def score(tree, n, weight, sums):
    return sum(
        weight * d * d - 2 * sums[ij] * d for ij, d in distances(tree, n).items()
    )


def copy_tree(tree):
    return {v: set(nbr) for v, nbr in tree.items()}


def cut(tree, s, t):
    # Suppress the source vertex t on the residual side.
    forest = copy_tree(tree)
    unlink(forest, s, t)
    u, v = forest.pop(t)
    forest[u].remove(t)
    forest[v].remove(t)
    link(forest, u, v)
    residual = {x: forest[x] for x in rooted(forest, u)[0]}
    return forest, residual, pair(u, v)


def apply(tree, move):
    s, t, (u, v) = move
    forest, _, _ = cut(tree, s, t)
    unlink(forest, u, v)
    link(forest, u, t)
    link(forest, v, t)
    link(forest, s, t)
    return forest


def sides(tree, n, masses):
    """Component sums, keyed by (vertex inside, neighbour outside)."""
    order, parent, _ = rooted(tree, 0)
    value = {u: masses[u] if u < n else 0 for u in tree}
    for u in reversed(order[1:]):
        value[parent[u]] += value[u]
    result = {}
    for u in order[1:]:
        v = parent[u]
        result[u, v] = value[u]
        result[v, u] = value[0] - value[u]
    return result


class Sweep:
    """Score tables for a single current tree."""

    def __init__(self, tree, n, weight, sums):
        self.tree = tree
        self.n = n
        self.weight = weight
        self.size = sides(tree, n, [1] * n)
        d = distances(tree, n)
        self.base = sum(weight * v * v - 2 * sums[e] * v for e, v in d.items())
        grad = {ij: 2 * (weight * v - sums[ij]) for ij, v in d.items()}
        rows = [
            sides(tree, n, [grad.get(pair(i, j), 0) for j in range(n)])
            for i in range(n)
        ]
        self.block = {a: sides(tree, n, [r[a] for r in rows]) for a in self.size}

    def targets(self, s, t):
        """For a fixed cut yield (height sum, score, target, NNI, identity)."""
        if t < self.n:
            yield 0, self.base, None, False, True
            return
        u, v = pair(*(self.tree[t] - {s}))
        yield 0, self.base, (u, v), False, True
        p = (s, t)
        size, block = self.size, self.block
        b = self.n - size[p]
        for l, r in [((u, t), (v, t)), ((v, t), (u, t))]:
            # The two initial states refer to the same suppressed edge.
            stack = [(l, 1, 0, 0, 0)]
            while stack:
                side, k, m, q, g = stack.pop()
                x, y = side
                for w in self.tree[x] - {y}:
                    z = (w, x)
                    a = size[side] + size[z]
                    m1 = m + b - a
                    q1 = q + 2 * m + 2 * (k - 1) * a + b - size[side] + size[z]
                    g1 = g + block[p][t, s] - block[p][side] - block[p][z]
                    within = (
                        block[z][x, w]
                        - block[z][p]
                        - block[l][r]
                        + self.weight * (size[l] - size[z]) * (size[z] + size[r])
                    )
                    value = self.base + within + g1 + self.weight * size[p] * q1
                    yield m1, value, pair(x, w), k == 1, False
                    stack.append((z, k + 1, m1, q1, g1))

    def spr(self):
        for s, t in self.size:
            if t >= self.n:
                for _, value, edge, nni, identity in self.targets(s, t):
                    yield (s, t, edge), value, nni, identity

    def best_tbr(self):
        """Include the original attachment on either side of every cut."""
        best = None
        for s, t in self.size:
            if s > t:
                continue
            left = radix(self.targets(t, s), self.n)
            right = radix(self.targets(s, t), self.n)
            value, x, y, e, f = couple(left, right, self.weight, self.base)
            key = (value, s, t, x, y, e, f)
            if best is None or key < best:
                best = key
        value, s, t, _, _, e, f = best
        return (s, t, e, f), value


def radix(rows, n):
    """Minimum (score, edge) per height sum, in increasing sum order."""
    # |m| < n^2. Use two stable digits in base 2n.
    for digit in (1, 2 * n):
        buckets = [[] for _ in range(2 * n)]
        for row in rows:
            buckets[((row[0] + n * n) // digit) % (2 * n)].append(row)
        rows = [row for bucket in buckets for row in bucket]
    unique = []
    for m, v, e, _, _ in rows:
        if unique and unique[-1][0] == m:
            unique[-1] = min(unique[-1], (m, v, e))
        else:
            unique.append((m, v, e))
    return unique


def couple(left, right, weight, base):
    """Minimize the coupled score with a lower envelope of lines."""
    hull = []
    for row in reversed(left):
        c, r, _ = row
        while len(hull) >= 2:
            a, p, _ = hull[-2]
            b, q, _ = hull[-1]
            if (q - p) * (b - c) < (r - q) * (a - b):
                break
            hull.pop()
        hull.append(row)
    i = 0
    best = None
    for x, v, f in right:
        while i + 1 < len(hull):
            a, p, _ = hull[i]
            b, q, _ = hull[i + 1]
            if q - p > 2 * weight * (a - b) * x:
                break
            i += 1
        y, u, e = hull[i]
        key = (u + v - base + 2 * weight * x * y, x, y, e, f)
        if best is None or key < best:
            best = key
    return best


def apply_tbr(tree, move):
    s, t, e, f = move
    out = copy_tree(tree)
    unlink(out, s, t)
    for vertex, target in ((s, e), (t, f)):
        if target is None:
            continue
        u, v = out[vertex]
        unlink(out, u, vertex)
        unlink(out, v, vertex)
        link(out, u, v)
        a, b = target
        unlink(out, a, b)
        link(out, a, vertex)
        link(out, b, vertex)
    link(out, s, t)
    return out


def all_moves(tree, n, weight, sums):
    """Yield (move, score, is_NNI, is_identity) for every directed regraft."""
    yield from Sweep(tree, n, weight, sums).spr()


def descend(tree, n, weight, sums, mode="SPR"):
    """Strict best improvement. Ties use move order or the cut and height sums."""
    if mode not in {"NNI", "SPR", "TBR"}:
        raise ValueError("unknown move type")
    history = []
    while True:
        scan = Sweep(tree, n, weight, sums)
        if mode == "TBR":
            move, value = scan.best_tbr()
            update = apply_tbr
        else:
            value, move = min(
                ((v, m) for m, v, local, _ in scan.spr() if mode == "SPR" or local),
                default=(scan.base, None),
            )
            update = apply
        if value >= scan.base:
            return tree, scan.base, history
        history.append(move)
        tree = update(tree, move)


def add_leaf(tree, leaf, fork, graft):
    result = copy_tree(tree)
    u, v = graft
    unlink(result, u, v)
    link(result, u, fork)
    link(result, v, fork)
    link(result, leaf, fork)
    return result
