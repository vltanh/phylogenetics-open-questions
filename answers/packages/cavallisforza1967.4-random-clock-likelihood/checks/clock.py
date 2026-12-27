"""Brownian tree likelihoods, random-clock transforms, and certified weight fitting."""

from math import exp, fsum, isfinite, log, pi, sqrt


def edges(tree):
    result = []

    def visit(node):
        if isinstance(node, int):
            return (node,)
        a, b = map(visit, node)
        result.extend([a, b])
        return tuple(sorted(a + b))

    leaves = visit(tree)
    if not leaves or leaves != tuple(range(len(leaves))):
        raise ValueError(
            "the tree must use consecutive unique leaf indices starting at zero"
        )
    return result


def probes(tree, tip_vectors):
    return {
        c: sum(sum(vector[i] for i in c) ** 2 for vector in tip_vectors) / 2
        for c in edges(tree)
    }


def covariance(tree, clock):
    cs = edges(tree)
    if not cs or any(not isfinite(clock[c]) or clock[c] <= 0 for c in cs):
        raise ValueError(
            "a tree with at least two tips and positive finite edge variances is required"
        )
    n = max(max(c) for c in cs) + 1
    return [
        [sum(clock[c] for c in cs if i in c and j in c) for j in range(n)]
        for i in range(n)
    ]


def cholesky(K):
    n = len(K)
    L = [[0.0] * n for _ in K]
    for i in range(n):
        for j in range(i + 1):
            v = K[i][j] - fsum(L[i][k] * L[j][k] for k in range(j))
            L[i][j] = sqrt(v) if j == i else v / L[j][j]
    return L


def tip_log_density(tree, clock, traits, root):
    """One clock realization shared by all conditionally independent traits."""
    L = cholesky(covariance(tree, clock))
    n = len(L)
    if len(root) != len(traits) or any(len(x) != n for x in traits):
        raise ValueError("trait dimension")
    value = -len(traits) * (n * log(2 * pi) / 2 + fsum(log(L[i][i]) for i in range(n)))
    for x, mu in zip(traits, root):
        v = []
        for i in range(n):
            v.append((x[i] - mu - fsum(L[i][k] * v[k] for k in range(i))) / L[i][i])
        value -= fsum(z * z for z in v) / 2
    return value


def joint_log_density(tree, clock, positions, root):
    """Original node-coordinate joint density, conditional on the root position."""

    def visit(node, parent):
        if isinstance(node, int):
            clade = (node,)
        else:
            clade = tuple(sorted(leaves(node)))
        x = positions[clade]
        w = clock[clade]
        if len(x) != len(parent) or w <= 0:
            raise ValueError("invalid position or edge variance")
        h = -len(x) * log(2 * pi * w) / 2 - fsum(
            (a - b) ** 2 for a, b in zip(x, parent)
        ) / (2 * w)
        return (
            h if isinstance(node, int) else h + fsum(visit(child, x) for child in node)
        )

    def leaves(node):
        return [node] if isinstance(node, int) else leaves(node[0]) + leaves(node[1])

    return fsum(visit(child, root) for child in tree)


def fit_weights(logdensities, tol=1e-8, max_iter=10000):
    """Fit component weights at supplied per-block log densities. Return likelihood and global gap."""
    if not logdensities or not logdensities[0]:
        raise ValueError("empty component table")
    k = len(logdensities[0])
    N = len(logdensities)
    if any(len(row) != k for row in logdensities):
        raise ValueError("ragged component table")
    if any(not isfinite(x) for row in logdensities for x in row):
        raise ValueError("provide finite component log densities")
    offsets = [max(row) for row in logdensities]
    f = [[exp(v - off) for v in row] for row, off in zip(logdensities, offsets)]
    w = [1 / k] * k

    def state():
        m = [fsum(a * b for a, b in zip(w, row)) for row in f]
        if min(m) <= 0:
            raise ArithmeticError(
                "likelihood underflow; rescale data or use higher precision"
            )
        score = [fsum(row[h] / v for row, v in zip(f, m)) for h in range(k)]
        return m, score

    for _ in range(max_iter):
        m, score = state()
        j = max(range(k), key=score.__getitem__)
        if score[j] - N <= tol:
            break
        d = [row[j] / v - 1 for row, v in zip(f, m)]
        lo, hi = 0.0, 1.0
        for __ in range(60):
            t = (lo + hi) / 2
            if t == lo or t == hi:
                break
            deriv = fsum(a / (1 + t * a) for a in d)
            if deriv > 0:
                lo = t
            else:
                hi = t
        t = (lo + hi) / 2
        if t == 1 and min(row[j] for row in f) == 0:
            t = lo
        w = [a * (1 - t) for a in w]
        w[j] += t
    m, score = state()
    return w, fsum(offsets) + fsum(log(v) for v in m), max(0.0, max(score) - N)


def realize_planar(tree, lengths):
    """Realize strictly triangle-compatible descendant vector lengths by planar tip vectors."""
    out = {}

    def subtree(node, x, y):
        if isinstance(node, int):
            out[node] = (x, y)
            return (node,)
        ca, cb = (tuple(sorted(flatten(ch))) for ch in node)
        a, b = lengths[ca], lengths[cb]
        r = sqrt(x * x + y * y)
        if not abs(a - b) < r < a + b:
            raise ValueError("incompatible strict triangle lengths")
        h = (r * r + a * a - b * b) / (2 * r)
        v = sqrt(max(0, a * a - h * h))
        u, w = (h * x - v * y) / r, (h * y + v * x) / r
        subtree(node[0], u, w)
        subtree(node[1], x - u, y - w)

    def flatten(node):
        return [node] if isinstance(node, int) else flatten(node[0]) + flatten(node[1])

    for sub in tree:
        key = tuple(sorted(flatten(sub)))
        subtree(sub, lengths[key], 0.0)
    return [[out[i][j] for i in range(len(out))] for j in (0, 1)]


def epoch_queries(cuts, tip):
    return [sum(sum(tip[i] for i in C) ** 2 for C in cut) / 2 for cut in cuts]


def realize_calendar(cuts, levels, choose, total=0.0):
    """Scalar inverse in a neighborhood with prescribed signs of successive differences."""

    def split(s, prod, sign):
        delta = sqrt(s * s - 4 * prod) * sign
        return (s + delta) / 2, (s - delta) / 2

    first = sorted(cuts[0])
    a, b = split(total, (total * total - 2 * levels[0]) / 2, choose[0])
    sums = dict(zip(first, [a, b]))
    for j in range(1, len(cuts)):
        (old,) = cuts[j - 1] - cuts[j]
        child = sorted(cuts[j] - cuts[j - 1])
        sums.update(
            zip(child, split(sums.pop(old), levels[j - 1] - levels[j], choose[j]))
        )
    return [sums[(i,)] for i in range(len(sums))]
