"""Rational checks and optimization for an interior CFN likelihood certificate."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from math import floor, isqrt, prod


def normalize_counts(counts, size):
    folded = defaultdict(F)
    for pattern, count in counts.items():
        if len(pattern) != size or any(x not in (-1, 1) for x in pattern) or count < 0:
            raise ValueError("expected nonnegative counts on fully observed binary patterns")
        if count:
            folded[tuple(pattern[0] * x for x in pattern)] += F(count)
    total = sum(folded.values())
    if total <= 0:
        raise ValueError("expected a nonempty alignment")
    return {pattern: weight / total for pattern, weight in folded.items()}


class Tree:
    """An unrooted binary tree with leaves numbered 0 through size-1."""

    def __init__(self, size, edges):
        self.size = size
        self.edges = tuple((u, v) for u, v in edges)
        self.neighbors = defaultdict(list)
        for e, (u, v) in enumerate(self.edges):
            self.neighbors[u].append((v, e))
            self.neighbors[v].append((u, e))
        if (size < 3 or len(self.edges) != 2 * size - 3
                or not set(range(size)) <= self.neighbors.keys()
                or any(len(ns) != (1 if v in range(size) else 3)
                       for v, ns in self.neighbors.items())):
            raise ValueError("expected an unrooted binary tree")
        self.root = next(v for v in self.neighbors if v not in range(size))
        self.order = self.walk(self.root)
        if len(self.order) != len(self.neighbors):
            raise ValueError("expected a connected acyclic tree")

    def walk(self, start):
        order = [(start, None, None)]
        visited = {start}
        for v, _, _ in order:
            for w, e in self.neighbors[v]:
                if w not in visited:
                    order.append((w, v, e))
                    visited.add(w)
        return order

    def correlation(self, fidelity):
        result = {}
        for leaf in range(self.size):
            value = {leaf: F(1)}
            for node, parent, e in self.walk(leaf)[1:]:
                value[node] = value[parent] * fidelity[e]
            for other in range(leaf + 1, self.size):
                result[leaf, other] = value[other]
        return result

    def branch_leaf(self, root, excluded):
        node, parent = root, excluded
        while node not in range(self.size):
            node, parent = next(w for w, _ in self.neighbors[node] if w != parent), node
        return node

    def edge_squared(self, correlation):
        def c(a, b):
            return correlation[tuple(sorted((a, b)))]

        for u, v in self.edges:
            if v in range(self.size):
                u, v = v, u
            right = [self.branch_leaf(w, v) for w, _ in self.neighbors[v] if w != u]
            if u in range(self.size):
                a, b = right
                yield c(u, a) * c(u, b) / c(a, b)
            else:
                a, b = [self.branch_leaf(w, u) for w, _ in self.neighbors[u] if w != v]
                c_leaf, d = right
                yield c(a, c_leaf) * c(b, d) / (c(a, b) * c(c_leaf, d))

    def probability(self, fidelity, pattern, differentiated=()):
        """Folded probability or mixed derivative, by one pruning pass."""
        diff = set(differentiated)
        messages = {v: [F(1), F(1)] for v in self.neighbors}
        for v in range(self.size):
            messages[v][0] = F(pattern[v] == 1)
            messages[v][1] = F(pattern[v] == -1)
        for v, parent, edge in reversed(self.order[1:]):
            pos, neg = messages[v]
            th = fidelity[edge]
            if edge in diff:
                same, change = F(1, 2), F(-1, 2)
            else:
                same, change = (1 + th) / 2, (1 - th) / 2
            messages[parent][0] *= same * pos + change * neg
            messages[parent][1] *= change * pos + same * neg
        return sum(messages[self.root])


def quartet_pairings(quartet):
    a, b, c, d = quartet
    return (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))


def quartet_products(correlation, quartet):
    return {pairing: prod(correlation[pair] for pair in pairing)
            for pairing in quartet_pairings(quartet)}


def tree_from_quartets(size, quartets):
    """Recover a binary tree from a complete table of unique quartet splits."""
    expected = set(combinations(range(size), 4))
    if size < 3 or quartets.keys() != expected or any(
            split not in quartet_pairings(q) for q, split in quartets.items()):
        raise ValueError("expected a complete table of binary quartet splits")
    violations = dict.fromkeys(combinations(range(size), 2), 0)

    def update(quartet, delta):
        for pair in combinations(quartet, 2):
            if pair not in quartets[quartet]:
                violations[pair] += delta

    for quartet in quartets:
        update(quartet, 1)
    active = list(range(size))
    deleted = []
    while len(active) > 3:
        pair = next((pair for pair in combinations(active, 2) if not violations[pair]), None)
        if pair is None:
            raise ValueError("empirical quartet splits are incompatible")
        survivor, drop = pair
        active.remove(drop)
        for triple in combinations(active, 3):
            update(tuple(sorted((drop,) + triple)), -1)
        deleted.append((survivor, drop))
    edges = [(leaf, size) for leaf in active]
    for v, (survivor, drop) in enumerate(reversed(deleted), start=size + 1):
        edge = next(e for e in edges if survivor in e)
        neighbor = next(w for w in edge if w != survivor)
        edges.remove(edge)
        edges.extend(((survivor, v), (drop, v), (neighbor, v)))
    tree = Tree(size, edges)
    correlation = tree.correlation((F(1, 2),) * len(edges))
    for quartet, split in quartets.items():
        products = quartet_products(correlation, quartet)
        if products[split] != max(products.values()):
            raise ValueError("empirical quartet splits are incompatible")
    return tree


def candidate_from_moments(counts, size, bits):
    """A dyadic candidate from the empirical quartet and path formulas."""
    weights = normalize_counts(counts, size)
    pairs = {(a, b): sum(r * x[a] * x[b] for x, r in weights.items())
             for a, b in combinations(range(size), 2)}
    if not pairs or min(pairs.values()) <= 0:
        raise ValueError("candidate requires positive empirical pair correlations")
    quartets = {}
    for quartet in combinations(range(size), 4):
        products = quartet_products(pairs, quartet)
        ranking = sorted(products, key=products.get, reverse=True)
        if products[ranking[0]] == products[ranking[1]]:
            raise ValueError("a candidate quartet has tied largest pair products")
        quartets[quartet] = ranking[0]
    tree = tree_from_quartets(size, quartets)
    scale = 1 << bits
    result = []
    for square in tree.edge_squared(pairs):
        rounded = F(isqrt((square.numerator * scale ** 2) // square.denominator), scale)
        if not 0 < rounded < 1:
            raise ValueError("the moment centre is outside the interior of the parameter cube")
        result.append(rounded)
    return tree, tuple(result)


def derivatives(tree, fidelity, frequencies, need_hessian):
    d = len(fidelity)
    gradient = [F(0)] * d
    hessian = [[F(0)] * d for _ in range(d)] if need_hessian else None
    chi2 = F(-1)
    for x, r in frequencies.items():
        q = tree.probability(fidelity, x)
        chi2 += r ** 2 / q
        log_derivative = [tree.probability(fidelity, x, (i,)) / q for i in range(d)]
        for i in range(d):
            gradient[i] += r * log_derivative[i]
            if need_hessian:
                for j in range(i + 1):
                    mixed = tree.probability(fidelity, x, (i, j)) / q if i != j else 0
                    value = r * (mixed - log_derivative[i] * log_derivative[j])
                    hessian[i][j] += value
                    if i != j:
                        hessian[j][i] += value
    return chi2, tuple(gradient), hessian


def positive_definite(matrix, shift):
    """Test that matrix minus shift times the identity is positive definite."""
    d = len(matrix)
    work = [[matrix[i][j] - (shift if i == j else 0) for j in range(d)] for i in range(d)]
    for pivot in range(d):
        scale = work[pivot][pivot]
        if scale <= 0:
            return False
        for i in range(pivot + 1, d):
            for j in range(i, d):
                work[i][j] -= work[pivot][i] * work[pivot][j] / scale
    return True


@dataclass(frozen=True)
class Certificate:
    size: int
    edges: tuple
    frequencies: tuple
    centre: tuple
    radius: F
    smoothness: F
    curvature: F
    chi2: F


def certify(tree, centre, counts, slack=None, curvature=None, *, slack_bits=40):
    """Prove global uniqueness if the localization and curvature tests pass."""
    centre = tuple(map(F, centre))
    if len(centre) != len(tree.edges) or any(not 0 < t < 1 for t in centre):
        raise ValueError("expected an interior centre")
    frequencies = normalize_counts(counts, tree.size)
    chi2, _, hessian = derivatives(tree, centre, frequencies, need_hessian=True)
    if slack is None:
        scale = 1 << slack_bits
        s = F(1 + isqrt(floor(8 * chi2 * scale ** 2)), scale)
    else:
        s = F(slack)
    if s <= 0 or s ** 2 <= 8 * chi2:
        raise ValueError("correlation slack is too small")
    corr = tree.correlation(centre)
    g = min(corr.values())
    if s >= g / 2:
        raise ValueError("correlation slack is too large")
    for quartet in combinations(range(tree.size), 4):
        ordered = sorted(quartet_products(corr, quartet).values())
        if ordered[-1] - ordered[-2] <= 4 * s:
            raise ValueError("a reference quartet lacks its required margin")
    radius = 4 * s / g
    if any(t <= radius or t >= 1 - radius for t in centre):
        raise ValueError("the branch box meets the parameter boundary")
    d = len(centre)
    b = 1 / (1 - max(centre) - radius)
    smoothness = 2 * d * b ** 2
    drift = 6 * d ** 2 * b ** 3 * radius
    negative_hessian = [[-entry for entry in row] for row in hessian]
    if curvature is None:
        if not positive_definite(negative_hessian, drift):
            raise ValueError("curvature cannot be certified over the branch box")
        curvature = min(smoothness / 2, F(1))
        while not positive_definite(negative_hessian, drift + curvature):
            curvature /= 2
    elif F(curvature) <= 0 or not positive_definite(negative_hessian, drift + F(curvature)):
        raise ValueError("curvature bound does not pass the positive-definite test")
    return Certificate(tree.size, tree.edges, tuple(frequencies.items()), centre, radius,
                       smoothness, F(curvature), chi2)


def fit(certificate, tolerance):
    """Rounded projected gradient with a rational a posteriori error bound."""
    epsilon = F(tolerance)
    if epsilon <= 0:
        raise ValueError("tolerance must be positive")
    tree = Tree(certificate.size, certificate.edges)
    frequencies = dict(certificate.frequencies)
    centre, radius, L, mu = (certificate.centre, certificate.radius,
                             certificate.smoothness, certificate.curvature)
    d = len(centre)
    a = min(F(1), 2 * mu * epsilon / L ** 2)
    grid = a * mu / (2 * d * L)

    def project(value, t):
        return max(t - radius, min(t + radius, value))

    point, iterations = centre, 0
    while True:
        _, gradient, _ = derivatives(tree, point, frequencies, need_hessian=False)
        bound = sum(g ** 2 for g in gradient) / (2 * mu)
        if bound <= epsilon:
            return point, bound, iterations
        projected = [project(x + g / L, t) for x, g, t in zip(point, gradient, centre)]
        point = tuple(project(round(x / grid) * grid, t) for x, t in zip(projected, centre))
        iterations += 1
