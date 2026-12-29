"""Rational bounds and replayable cuts for continuous quartet pseudolikelihood."""

from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction as F
from heapq import heappush, heappop
from itertools import count
from typing import NamedTuple

from quartets import Parent, QuartetOracle, UNIFORM, likelihood, validate_counts


def interval(spec, key):
    item = spec[key] if isinstance(spec, Mapping) else spec
    return tuple(map(F, item)) if isinstance(item, tuple) else (F(item), F(item))


@dataclass(frozen=True)
class Box:
    """Use one survival range per arc and one first-parent range per hybrid."""

    shape: tuple
    samples: tuple
    common: bool
    ranges: tuple

    def __post_init__(self):
        if not self.shape or self.shape[0] or type(self.common) is not bool:
            raise ValueError("supply a rooted DAG and a Boolean mode")
        for v, row in enumerate(self.shape[1:], 1):
            if not 1 <= len(row) <= 2 or any(type(u) is not int or not 0 <= u < v for u in row):
                raise ValueError("parents must precede children")
        if any(type(i) is not int or not 0 <= i < len(self.shape) for i in self.samples):
            raise ValueError("unknown sample vertex")
        if sum(len(row) + (len(row) == 2) for row in self.shape) != len(self.ranges):
            raise ValueError("missing parameter")
        for a, b in self.ranges:
            if not isinstance(a, F) or not isinstance(b, F) or not 0 <= a <= b <= 1:
                raise ValueError("expected ordered rational bounds inside [0,1]")

    @classmethod
    def create(cls, shape, samples, survival, inheritance, *, common=False):
        """Ranges are scalars, endpoint pairs or dictionaries.

        A survival dictionary uses keys (child, slot). Inheritance keys are
        hybrid vertices. The second probability is a complement.
        """
        shape = tuple(tuple(row) for row in shape)
        arcs = tuple(interval(survival, (v, j)) for v, row in enumerate(shape)
                     for j in range(len(row)))
        mixing = tuple(interval(inheritance, v) for v, row in enumerate(shape) if len(row) == 2)
        return cls(shape, tuple(samples), common, arcs + mixing)

    @property
    def width(self):
        return max((b - a for a, b in self.ranges), default=F(0))

    def children(self):
        """Bisect a widest coordinate. Both children include the midpoint."""
        width = self.width
        if width == 0:
            raise ValueError("a singleton box cannot be split")
        i = next(j for j, (a, b) in enumerate(self.ranges) if b - a == width)
        a, b = self.ranges[i]
        m = (a + b) / 2
        return tuple(Box(self.shape, self.samples, self.common,
                         self.ranges[:i] + (bounds,) + self.ranges[i + 1:])
                     for bounds in ((a, m), (m, b)))

    def endpoint(self, side=None):
        """Use matching endpoints of all probability intervals, or the legal midpoint."""
        def take(ab):
            return sum(ab) / 2 if side is None else ab[side]

        z = iter(self.ranges)
        weights = iter(self.ranges[sum(map(len, self.shape)):])
        edges = []
        for row in self.shape:
            if len(row) == 2:
                a, b = next(weights)
                mix = (take((a, b)), take((1 - b, 1 - a)))
            else:
                mix = (F(1),)
            edges.append(tuple(Parent(u, take(next(z)), mix[j]) for j, u in enumerate(row)))
        return tuple(edges)

    def tables(self, rows):
        rows = tuple(rows)
        lower, upper = self.endpoint(0), self.endpoint(1)
        low = _Bounds(lower, upper, self.common)
        high = _Bounds(upper, lower, self.common)
        center = QuartetOracle(self.endpoint(), common=self.common)
        tables = []
        for oracle in (low, center, high):
            tables.append({q: oracle.cf(tuple(self.samples[i] for i in q)) for q in rows})
        return tuple(tables)


class _Bounds(QuartetOracle):
    """Routing and survival use one corner. Merger factors use its opposite.

    The endpoint weights need not sum to one. Only a feasible point defines
    an actual probability law.
    """

    def __init__(self, routing, merging, common):
        self.parents = routing
        self.common = common
        self._merger_edges = merging
        self.cache = {(0, 0, 0, 0): UNIFORM}


class Node(NamedTuple):
    root: int
    path: str
    feasible: F
    upper: F


def evaluate(root, path, domain, counts):
    low, feasible, high = domain.tables(counts)
    for q in counts:
        if not all(a <= b <= d for a, b, d in zip(low[q], feasible[q], high[q], strict=True)):
            raise ArithmeticError("inconsistent interval")
    return Node(root, path, F(likelihood(feasible, counts)), min(F(1), likelihood(high, counts)))


@dataclass(frozen=True)
class Certificate:
    lower: F
    upper: F
    witness: Node
    frontier: tuple
    possible: frozenset
    guaranteed: frozenset


def finish(candidates, witness, frontier, attained):
    bounds = {}
    for node in frontier:
        label = candidates[node.root][0]
        bounds[label] = max(node.upper, bounds.get(label, F(0)))
    leader = max(bounds, key=bounds.get)
    upper = bounds[leader]
    runner = max((u for t, u in bounds.items() if t != leader), default=F(0))
    possible = frozenset(t for t, u in bounds.items() if u >= witness.feasible)
    guaranteed = frozenset(t for t, v in attained.items() if v >= (runner if t == leader else upper))
    return Certificate(witness.feasible, upper, witness, tuple(frontier), possible, guaranteed)


def search(candidates, counts, tolerance):
    """Bound the global score to a positive absolute tolerance.

    A candidate is a (label, Box) pair. Repeated labels represent unions.
    Labels outside possible cannot win. Every guaranteed label attains the
    global maximum. The certificate includes a binary cut for replay.
    """
    validate_counts(counts)
    candidates, tolerance = tuple(candidates), F(tolerance)
    if not candidates or tolerance <= 0:
        raise ValueError("supply a nonempty panel and positive tolerance")
    order, frontier, attained = count(), [], {}
    witness = None

    def enqueue(root, path, box):
        nonlocal witness
        node = evaluate(root, path, box, counts)
        if witness is None or node.feasible > witness.feasible:
            witness = node
        label = candidates[root][0]
        attained[label] = max(node.feasible, attained.get(label, F(0)))
        heappush(frontier, (-node.upper, next(order), node, box))

    for j, (_, domain) in enumerate(candidates):
        enqueue(j, "", domain)
    while -frontier[0][0] > witness.feasible + tolerance:
        _, _, node, box = heappop(frontier)
        for i, child in enumerate(box.children()):
            enqueue(node.root, node.path + str(i), child)
    return finish(candidates, witness, tuple(entry[2] for entry in frontier), attained)


def verify(candidates, counts, tolerance, cert):
    """Check the branch cover and recompute every bound and feasible witness."""
    validate_counts(counts)
    candidates = tuple(candidates)
    if not candidates or not cert.frontier or F(tolerance) <= 0:
        return False
    leaves = {(node.root, node.path): node for node in cert.frontier}
    if len(leaves) != len(cert.frontier):
        return False
    prefixes = {(n.root, n.path[:j]) for n in cert.frontier for j in range(len(n.path))}
    pending = [(r, "", box) for r, (_, box) in enumerate(candidates)]
    attained, seen = {}, False
    while pending:
        r, path, box = pending.pop()
        key = r, path
        node = evaluate(r, path, box, counts)
        label = candidates[r][0]
        attained[label] = max(node.feasible, attained.get(label, F(0)))
        seen = seen or cert.witness == node
        if key in leaves:
            if leaves.pop(key) != node or key in prefixes:
                return False
        else:
            if key not in prefixes or not box.width:
                return False
            pending.extend((r, path + str(i), d) for i, d in enumerate(box.children()))
    return (seen and not leaves and max(attained.values()) == cert.lower
            and cert == finish(candidates, cert.witness, cert.frontier, attained)
            and cert.lower <= cert.upper <= cert.lower + F(tolerance))


def compare_images(left, right, rows, mesh):
    """Certify disjoint images, find a common point, or leave overlap unresolved."""
    mesh, rows = F(mesh), tuple(rows)
    if mesh <= 0:
        raise ValueError("use a positive mesh")
    pending, unresolved = [(left, right)], False
    while pending:
        a, b = pending.pop()
        l, p, u = a.tables(rows)
        m, q, v = b.tables(rows)
        if p == q:
            return "overlap", p
        if any(u[r][i] < m[r][i] or v[r][i] < l[r][i] for r in rows for i in range(3)):
            continue
        if max(a.width, b.width) <= mesh:
            unresolved = True
        elif a.width >= b.width:
            pending.extend((child, b) for child in a.children())
        else:
            pending.extend((a, child) for child in b.children())
    return ("unresolved" if unresolved else "disjoint"), None
