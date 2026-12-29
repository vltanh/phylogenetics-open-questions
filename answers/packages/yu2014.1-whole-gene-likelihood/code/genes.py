"""Compilation from a rooted population network and binary gene trees."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb

from tape import coordinate


@dataclass(frozen=True)
class Arc:
    parent: int
    z: object

    def __post_init__(self):
        # Zero is the infinite-length limit. Use positive coordinates for finite fits.
        coordinate(self.z)


@dataclass(frozen=True)
class Node:
    first: Arc
    second: Arc | None = None
    gamma: object = 1

    def __post_init__(self):
        coordinate(self.gamma)
        if self.second is None and self.gamma != 1:
            raise ValueError("single parent has inheritance one")
        if self.second is not None and self.second.parent == self.first.parent:
            raise ValueError("hybrid parents must differ")


@dataclass(frozen=True)
class Network:
    rows: tuple[Node, ...]

    def __post_init__(self):
        for i, node in enumerate(self.rows):
            for arc in (node.first, node.second):
                if arc and (not isinstance(arc.parent, int) or not i < arc.parent <= len(self.rows)):
                    raise ValueError("each parent must have a larger vertex index")


def topology(tree, n):
    """Encode the clades of a nested binary tree on leaves 0, ..., n-1."""
    clades = set()

    def visit(t):
        if isinstance(t, int) and 0 <= t < n:
            f = 1 << t
        elif isinstance(t, tuple) and len(t) == 2:
            f = visit(t[0]) | visit(t[1])
        else:
            raise ValueError("invalid tree or leaf")
        if f in clades:
            raise ValueError("duplicate leaf")
        clades.add(f)
        return f

    if visit(tree) != (1 << n)-1:
        raise ValueError("missing leaf")
    return frozenset(clades)


def initial(network, origins):
    if not origins or not all(isinstance(p, int) and 0 <= p <= len(network.rows) for p in origins):
        raise ValueError("invalid sample locations")
    return tuple(tuple(1 << i for i, v in enumerate(origins) if v == p)
                 for p in range(len(network.rows)+1))


def push(H, p, F):
    return H[:p]+(tuple(sorted(H[p]+F)),)+H[p+1:]


def partitions(F):
    for bits in product((True, False), repeat=len(F)):
        yield tuple(v for v, b in zip(F, bits) if b), tuple(v for v, b in zip(F, bits) if not b)


def routes(tape, node, F, send):
    if node.second is None:
        return send(F, ())
    terms = []
    for L, R in partitions(F):
        i = send(L, R)
        if i:
            a = tape.power(tape.draw(node.gamma, 1, 0), len(L))
            b = tape.power(tape.draw(node.gamma, 0, 1), len(R))
            terms.append(tape.mul(tape.mul(a, b), i))
    return tape.sum(terms)


def elevate(tape, values):
    n = len(values)
    return (values[0],) + tuple(
        tape.add(tape.scale(values[j], Q(n-j, n)), tape.scale(values[j-1], Q(j, n)))
        for j in range(1, n)) + (values[-1],)


def basis(tape, z, d, j):
    if not 0 <= j <= d:
        return 0
    a = tape.power(tape.draw(z, 1, 0), j)
    b = tape.power(tape.draw(z, 0, 1), d-j)
    return tape.scale(tape.mul(a, b), comb(d, j))


def mix(tape, z, coefficients):
    """Group draw strings by success count and share the Bernstein basis."""
    d = len(coefficients)-1
    if d == 0:
        return coefficients[0]
    return tape.sum(tape.mul(c, basis(tape, z, d, j))
                    for j, c in enumerate(coefficients) if c)


def compile_tree(tape, network, origins, tree):
    """Return a register for the probability of the complete, unordered gene topology."""
    target = topology(tree, len(origins))
    start = initial(network, origins)

    def children(F):
        for i, j in combinations(range(len(F)), 2):
            b = F[i] | F[j]
            if b in target:
                yield tuple(sorted(F[:i]+F[i+1:j]+F[j+1:]+(b,)))

    @lru_cache(maxsize=None)
    def root(F):
        if len(F) == 1:
            return int(F[0] == (1 << len(origins))-1)
        return tape.average((root(G) for G in children(F)), comb(len(F), 2))

    @lru_cache(maxsize=None)
    def curve(i, H, arc, F, rest):
        d = comb(len(F), 2)
        exit_state = push(H, arc.parent, F)
        continuation = edge(i, exit_state, rest)
        if not d:
            return (continuation,)
        child_curves = [curve(i, H, arc, child, rest) for child in children(F)]
        if not child_curves:
            return (0,)*d + (continuation,)
        # All children have the same degree. Average first, including incompatible pairs as zero.
        values = tuple(tape.average(col, d) for col in zip(*child_curves))
        while len(values) < d:
            values = elevate(tape, values)
        return values + (continuation,)

    @lru_cache(maxsize=None)
    def edge(i, H, sends):
        if not sends:
            return vertex(i+1, H)
        arc, F = sends[0]
        return mix(tape, arc.z, curve(i, H, arc, F, sends[1:]))

    @lru_cache(maxsize=None)
    def vertex(i, H):
        if i == len(network.rows):
            return root(H[-1])
        node = network.rows[i]
        base = H[:i]+((),)+H[i+1:]

        def send(L, R):
            sends = ((node.first, L),)
            if node.second is not None:
                sends += ((node.second, R),)
            return edge(i, base, sends)

        return routes(tape, node, H[i], send)

    return vertex(0, start)


class Compiler:
    """Reuse a circuit for repeated gene topologies."""

    def __init__(self, tape):
        self.tape = tape
        self.cache = {}

    def locus(self, network, origins, trees):
        terms = []
        for tree in trees:
            key = (network, tuple(origins), topology(tree, len(origins)))
            if key not in self.cache:
                self.cache[key] = compile_tree(self.tape, network, origins, tree)
            terms.append(self.cache[key])
        return self.tape.average(terms, len(terms))

    def joint(self, network, loci):
        return self.tape.joint(self.locus(network, s, T) for s, T in loci)


def binary_networks(n, reticulations):
    """Generate simple rooted binary candidates in bottom-up orders. Orders can repeat a topology."""
    if n < 2 or reticulations < 0:
        raise ValueError("expected n >= 2 and a nonnegative reticulation count")
    root = 2*n+2*reticulations-2
    for hybrid in combinations(range(n, root), reticulations):
        capacity = [0]*n + [1 if i in hybrid else 2 for i in range(n, root+1)]

        def fill(rows):
            i = len(rows)
            if i == root:
                if not any(capacity):
                    yield Network(rows)
                return
            if capacity[i]:
                return
            possible = [j for j in range(max(i+1, n), root+1) if capacity[j]]
            for parents in combinations(possible, 2 if i in hybrid else 1):
                for j in parents:
                    capacity[j] -= 1
                arcs = tuple(Arc(j, f"z{i}_{j}") for j in parents)
                node = Node(*arcs, gamma=f"g{i}" if i in hybrid else 1)
                yield from fill(rows+(node,))
                for j in parents:
                    capacity[j] += 1

        yield from fill(())


def trio():
    """The B lineage chooses the AB side with probability g, and otherwise the BC side."""
    return Network((Node(Arc(4, 1)), Node(Arc(3, 1)), Node(Arc(5, 1)),
                    Node(Arc(4, 1), Arc(5, 1), "g"), Node(Arc(6, "x")), Node(Arc(6, "y"))))
