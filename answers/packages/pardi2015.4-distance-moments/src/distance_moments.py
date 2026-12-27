"""Exact rational reconstruction and comparison of weighted display networks.

The order of leaf pairs is itertools.combinations(labels, 2). A law maps each
joint distance tuple to its probability. Edge lengths, probabilities and
observations may be integers or fractions.Fraction.
"""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt, prod


def checked(law):
    result = {tuple(map(F, x)): F(p) for x, p in law.items()}
    if sum(result.values()) != 1 or any(p < 0 for p in result.values()):
        raise ValueError("Expected a probability mass")
    return {x: p for x, p in result.items() if p}


def displays(labels, edges, switches):
    """Enumerate a weighted network with independent incoming-edge choices.

    Each switch (i, j, p) keeps edge j with probability p and i otherwise.
    A choice must give a tree on the listed vertices.
    """
    labels = tuple(labels)
    edges = tuple((a, b, F(z)) for a, b, z in edges)
    switches = tuple((i, j, F(p)) for i, j, p in switches)
    incoming = [i for pair in switches for i in pair[:2]]
    if len(set(labels)) != len(labels) or len(labels) < 2:
        raise ValueError("Expected distinct labelled tips")
    if any(a == b or z <= 0 for a, b, z in edges):
        raise ValueError("Invalid edge")
    if len(set(incoming)) != len(incoming) or any(i not in range(len(edges)) for i in incoming):
        raise ValueError("Invalid switch indices")
    if any(not 0 < p < 1 for _, _, p in switches):
        raise ValueError("Expected interior probabilities")
    vertices = {a for i, j, _ in edges for a in (i, j)}
    if not set(labels) <= vertices:
        raise ValueError("Missing leaf")
    result = defaultdict(F)
    for s in product((0, 1), repeat=len(switches)):
        drop = {j if not b else i for b, (i, j, _) in zip(s, switches)}
        mass = prod(p if b else 1 - p for b, (_, _, p) in zip(s, switches))
        tree = {x: [] for x in vertices}
        for i, (a, b, z) in enumerate(edges):
            if i not in drop:
                tree[a].append((b, z))
                tree[b].append((a, z))
        if len(edges) - len(drop) != len(vertices) - 1 or any(len(tree[x]) != 1 for x in labels):
            raise ValueError("Invalid displayed tree")
        distances = []
        for i, a in enumerate(labels[:-1]):
            dist = {a: F(0)}
            stack = [a]
            while stack:
                x = stack.pop()
                for y, length in tree[x]:
                    if y not in dist:
                        dist[y] = dist[x] + length
                        stack.append(y)
            if len(dist) != len(tree):
                raise ValueError("Disconnected display")
            distances.extend(dist[b] for b in labels[i + 1:])
        result[tuple(distances)] += mass
    return checked(result)


def average(law, func):
    return sum(p * func(x) for x, p in law.items())


def root(z):
    if z < 0:
        raise ValueError("Negative radicand")
    r = F(isqrt(z.numerator), isqrt(z.denominator))
    if r * r != z:
        raise ValueError("Irrational gap in an exact rational scan")
    return r


def scan(labels, law, error=None):
    """Return the mean and oriented responses from a joint population law.

    The optional error is an independent centered finite noise law.
    """
    labels = tuple(labels)
    law = checked(law)
    pairs = tuple(combinations(labels, 2))
    n = len(pairs)
    if len(set(labels)) != len(labels) or len(labels) < 2:
        raise ValueError("Expected distinct labelled tips")
    error = checked({(F(0),) * n: F(1)} if error is None else error)
    if any(len(x) != n for x in set(law) | set(error)):
        raise ValueError("Distance dimension disagrees with the label list")
    if any(average(error, lambda x: x[i]) for i in range(n)):
        raise ValueError("Noise law must be centered")
    mean = tuple(average(law, lambda x: x[i]) for i in range(n))
    centered = {tuple(t - a for t, a in zip(x, mean)): p for x, p in law.items()}
    idx = {pair: i for i, pair in enumerate(pairs)}
    groups = []
    for a, b, c, d in combinations(labels, 4):
        sums = ((idx[a, b], idx[c, d]), (idx[a, c], idx[b, d]), (idx[a, d], idx[b, c]))
        for (i, j), (k, l) in combinations(sums, 2):
            def contrast(x, i=i, j=j, k=k, l=l):
                return x[i] + x[j] - x[k] - x[l]

            v, t, q = (average(centered, lambda x: contrast(x) ** r) for r in (2, 3, 4))
            d2, d3, d4 = (average(error, lambda x: contrast(x) ** r) for r in (2, 3, 4))
            v -= d2
            t -= d3
            q -= 6 * v * d2 + d4
            determinant = v * (q - v ** 2) - t ** 2
            if v < 0 or determinant < 0:
                raise ValueError("Incompatible population and error moments")
            if not v or determinant:
                continue
            g = tuple(
                average(centered, lambda x: x[h] * contrast(x))
                - average(error, lambda x: x[h] * contrast(x))
                for h in range(n)
            )
            gap = root((t / v) ** 2 + 4 * v)
            p = (1 - t / (v * gap)) / 2
            u = tuple(gap * z / v for z in g)
            if next(z for z in u if z) < 0:
                p, u = 1 - p, tuple(-z for z in u)
            match = [(r, w) for r, w in groups if contrast(w)]
            if not match:
                groups.append((p, u))
            elif match != [(p, u)]:
                raise ValueError("The isolating contrasts give inconsistent parameters")
    return mean, tuple(groups)


def matrix(n, vector):
    data = [[F(0)] * n for _ in range(n)]
    for (i, j), z in zip(combinations(range(n), 2), vector, strict=True):
        data[i][j] = data[j][i] = z
    return data


@dataclass(frozen=True)
class Junction:
    node: int
    port: int


def reconstruct(labels, law, error=None):
    """Recover a positive representative as edges and switch specifications."""
    labels = tuple(labels)
    n = len(labels)
    if any(isinstance(x, Junction) for x in labels):
        raise ValueError("Junction objects are reserved for internal vertices")
    mean, groups = scan(labels, law, error)
    D = matrix(n, mean)
    cycles = []
    for p, vector in groups:
        u = matrix(n, vector)
        hub = frozenset(i for i in range(n) if len(set(u[i]) - {0}) >= 2)
        if not hub:
            raise ValueError("Missing hybrid port")
        h = min(hub)
        by_value = defaultdict(set)
        for i in set(range(n)) - hub:
            by_value[u[h][i]].add(i)
        values = sorted(by_value, reverse=True)
        if len(values) < 3:
            raise ValueError("Short cycle")
        ports = [hub] + [frozenset(by_value[v]) for v in values]
        shift = (values[0] + values[-1]) / 2
        spine = [(a - b) / 2 for a, b in zip(values, values[1:])]
        cycles.append((ports, p, shift, spine))
        for i, j in combinations(range(n), 2):
            if (i in hub) != (j in hub):
                reduced = (p - F(1, 2)) * u[i][j]
            elif i in hub:
                reduced = F(0)
            else:
                reduced = abs(u[h][i] - u[h][j]) / 2
            D[i][j] -= reduced
            D[j][i] = D[i][j]

    def median(a, b, c):
        lengths = {(i, j, k): (D[i][j] + D[i][k] - D[j][k]) / 2
                   for i, j, k in [(a, b, c), (b, c, a), (c, a, b)]}
        return tuple(max(D[i][r] - z for (i, _, _), z in lengths.items()) for r in range(n))

    tips = {tuple(row): label for row, label in zip(D, labels)}
    nodes = sorted(set(tips) | {median(*t) for t in combinations(range(n), 3)})
    identifiers = {x: i for i, x in enumerate(nodes)}
    rings = {}
    for ports, p, shift, spine in cycles:
        center = median(*(min(g) for g in ports[:3]))
        if center in rings or center in tips:
            raise ValueError("Repeated cycle location")
        rings[center] = ports, p, shift, spine

    def endpoint(x, y):
        if x in tips:
            return tips[x]
        if x not in rings:
            return Junction(identifiers[x], 0)
        port = frozenset(i for i in range(n) if y[i] < x[i])
        return Junction(identifiers[x], rings[x][0].index(port))

    def distance(x, y):
        return max(abs(a - b) for a, b in zip(x, y))

    def minimum(x):
        _, _, shift, spine = rings[x]
        return (sum(spine) + abs(shift)) / 2

    edges, switches = [], []
    credit = {}
    for x, y in combinations(nodes, 2):
        length = distance(x, y)
        if any(distance(x, z) + distance(z, y) == length for z in nodes if z != x and z != y):
            continue
        a, b = endpoint(x, y), endpoint(y, x)
        attached = [z for z, vertex in ((x, a), (y, b))
                    if z in rings and vertex.port == 0]
        spare = (length - sum(minimum(z) for z in attached)) / (1 + len(attached))
        if spare <= 0:
            raise ValueError("No positive bridge allocation")
        for z in attached:
            credit[z] = minimum(z) + spare
        edges.append((a, b, spare))
    for x, (ports, p, shift, spine) in rings.items():
        vertices = [Junction(identifiers[x], i) for i in range(len(ports))]
        half = credit[x] - sum(spine) / 2
        switches.append((len(edges), len(edges) + 1, p))
        edges.append((vertices[0], vertices[1], half - shift / 2))
        edges.append((vertices[0], vertices[-1], half + shift / 2))
        edges.extend(zip(vertices[1:-1], vertices[2:], spine, strict=True))
    return tuple(edges), tuple(switches)


def reports(law, base, eta):
    """Mix exact distance reports with a shared full-support background."""
    law, base, eta = checked(law), checked(base), F(eta)
    if not 0 < eta < 1 or not law.keys() <= base.keys():
        raise ValueError("Invalid background or contamination probability")
    return {x: (1 - eta) * law.get(x, 0) + eta * b for x, b in base.items()}


def compare(candidates, data, prior, eta=F(1, 10), base=None):
    """Return summed Brier scores and posterior probabilities by candidate."""
    candidates = tuple(map(checked, candidates))
    prior = tuple(map(F, prior))
    if not prior or len(candidates) != len(prior) or min(prior) <= 0:
        raise ValueError("Supply a positive prior weight for each candidate")
    if base is None:
        alphabet = set().union(*candidates)
        base = {x: F(1, len(alphabet)) for x in alphabet}
    models = [reports(law, base, eta) for law in candidates]
    data = tuple(tuple(map(F, x)) for x in data)
    if not set(data) <= models[0].keys():
        raise ValueError("Observed distance tuple is outside the report alphabet")
    scores = [len(data) * (1 + sum(p * p for p in m.values()))
              - 2 * sum((m[x] for x in data), F(0)) for m in models]
    weights = [w * prod(m[x] for x in data) for w, m in zip(prior, models)]
    total = sum(weights)
    return tuple(scores), tuple(w / total for w in weights)
