"""Exact JC69 network likelihoods for haplotypes at independent loci."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache, reduce
from itertools import combinations, product
from operator import xor

from algebra import Poly


def _clock(D, mu):
    if not isinstance(D, int) or not isinstance(mu, int) or D <= 0 or mu < 0:
        raise ValueError("expected a positive denominator and a nonnegative numerator")


def _coordinate(v, probability=False):
    p = Poly.cast(v)
    if probability and not p:
        return Q(0)
    if len(p.terms) != 1 or not 0 < p.terms[0][1] <= 1:
        raise ValueError("expected a monomial with scale in (0, 1]")
    return p if p.variables else p.terms[0][1]


@dataclass(frozen=True)
class Arc:
    """From a child population to its parent. z = exp(-duration/D)."""

    parent: int
    z: object
    D: int = 2
    mu: int = 1

    def __post_init__(self):
        _clock(self.D, self.mu)
        object.__setattr__(self, "z", _coordinate(self.z))


@dataclass(frozen=True)
class Node:
    """Each lineage goes independently to first with probability gamma."""

    first: Arc
    second: Arc | None = None
    gamma: object = 1

    def __post_init__(self):
        object.__setattr__(self, "gamma", _coordinate(self.gamma, True))
        if self.second is None and self.gamma != 1:
            raise ValueError("a single parent has probability one")
        if self.second is not None and self.first.parent == self.second.parent:
            raise ValueError("a hybrid needs distinct parents")


@dataclass(frozen=True)
class Network:
    """Rows are in order from tips to root. The root has no row."""

    rows: tuple[Node, ...]
    D: int = 2
    mu: int = 1

    def __post_init__(self):
        _clock(self.D, self.mu)
        for i, node in enumerate(self.rows):
            for arc in (node.first, node.second):
                if arc is not None and (not isinstance(arc.parent, int)
                                        or not i < arc.parent <= len(self.rows)):
                    raise ValueError("parents must be later vertices")


def _add(table, key, value):
    total = table.get(key, 0) + value
    if total:
        table[key] = total
    else:
        table.pop(key, None)


@lru_cache(maxsize=32)
def _columns(n):
    for_zero = range(2, 1 << n, 2)
    result = []
    for rest in product(range(4), repeat=n-1):
        f = (reduce(xor, rest, 0),) + rest
        mode = tuple(int(bool(reduce(xor, (f[i] for i in range(n) if b >> i & 1), 0)))
                     for b in for_zero)
        result.append((f, mode))
    return result


def profiles(alignment):
    """Group the Fourier coefficients, storing masks without the first sample."""
    if not alignment or len({len(row) for row in alignment}) != 1:
        raise ValueError("expected a nonempty tuple of equal length sequences")
    n, s = len(alignment), len(alignment[0])
    table = {(0,)*((1 << (n-1))-1): 1}
    columns = {}
    for bases in zip(*alignment):
        if bases not in columns:
            if not all(b in "ACGT" for b in bases):
                raise ValueError("expected A, C, G or T")
            x = tuple("ACGT".index(b) for b in bases)
            col = {}
            for f, mode in _columns(n):
                parity = sum((a & b).bit_count() for a, b in zip(f, x)) % 2
                _add(col, mode, 1 - 2*parity)
            columns[bases] = col
        updated = {}
        for m, a in table.items():
            for q, b in columns[bases].items():
                _add(updated, tuple(i+j for i, j in zip(m, q)), a*b)
        table = updated
    return {m: Q(a, 4**(n*s)) for m, a in table.items()}


def _children(F):
    for i, j in combinations(range(len(F)), 2):
        yield tuple(sorted(F[:i] + F[i+1:j] + F[j+1:] + (F[i] ^ F[j],)))


def _routes(row, F):
    if row.second is None:
        yield Q(1), ((row.first, F),)
    else:
        for bits in product((0, 1), repeat=len(F)):
            a = tuple(m for m, b in zip(F, bits) if b)
            b = tuple(m for m, b in zip(F, bits) if not b)
            weight = row.gamma**len(a) * (1-row.gamma)**len(b)
            if weight:
                yield weight, ((row.first, a), (row.second, b))


def _response(net, origins, mode):
    full = (1 << len(origins)) - 1

    def degree(b):
        if b & 1:
            b ^= full
        return mode[(b >> 1)-1] if b else 0

    def hazard(F, D, mu):
        return D * (len(F)*(len(F)-1)//2) + mu * sum(map(degree, F))

    @lru_cache(maxsize=None)
    def spectrum(F, D, mu):
        A = hazard(F, D, mu)
        table = {(F, A): Q(1)}
        for child in _children(F):
            for (G, j), coeff in spectrum(child, D, mu).items():
                assert j < A
                v = D * coeff / (A-j)
                _add(table, (G, j), v)
                _add(table, (G, A), -v)
        return table

    @lru_cache(maxsize=None)
    def root(F):
        if len(F) < 2:
            return Q(1)
        A = hazard(F, net.D, net.mu)
        return Q(net.D, A) * sum(map(root, _children(F)))

    @lru_cache(maxsize=None)
    def outcomes(arc, F):
        table = {}
        for (G, j), coeff in spectrum(F, arc.D, arc.mu).items():
            _add(table, G, coeff * arc.z**j)
        return tuple(table.items())

    initial = tuple(tuple(1 << i for i, v in enumerate(origins) if v == p)
                    for p in range(len(net.rows)+1))
    states = {initial: Q(1)}
    for i, node in enumerate(net.rows):
        updated = {}
        for state, mass in states.items():
            for weight, sends in _routes(node, state[i]):
                exits = [outcomes(arc, F) for arc, F in sends]
                for choices in product(*exits):
                    current = list(state)
                    current[i] = ()
                    amount = mass * weight
                    for (arc, _), (G, factor) in zip(sends, choices):
                        p = arc.parent
                        current[p] = tuple(sorted(current[p] + G))
                        amount *= factor
                    _add(updated, tuple(current), amount)
        states = updated
    return sum(v*root(H[-1]) for H, v in states.items())


def locus(net, origins, alignment):
    """Score an ordered alignment, using one genealogy across the entire locus."""
    if len(origins) != len(alignment) or not all(
            isinstance(k, int) and 0 <= k <= len(net.rows) for k in origins):
        raise ValueError("expected a valid sampling vertex for each sequence")
    return Poly.cast(sum(a * _response(net, origins, m)
                         for m, a in profiles(alignment).items()))


def joint(net, loci):
    """Multiply independent locus likelihoods on a common network and design."""
    value = Poly.cast(1)
    for origins, alignment in loci:
        value *= locus(net, origins, alignment)
    return value


def ranked(net, ranks, intervals, denominator):
    """Set durations from common vertex ages on a network with all z equal to one.

    Include the root in ranks. The kth interval variable is exp(-gap[k]/denominator).
    Each finite population clock denominator must divide denominator.
    """
    if not isinstance(denominator, int) or denominator <= 0:
        raise ValueError("expected a positive common denominator")
    if len(ranks) != len(net.rows) + 1 or not all(
            isinstance(k, int) and 0 <= k <= len(intervals) for k in ranks):
        raise ValueError("expected a vertex rank in the interval range")
    gaps = tuple(_coordinate(x) for x in intervals)

    def dated(i, arc):
        if arc is None:
            return None
        lo, hi = ranks[i], ranks[arc.parent]
        if lo > hi:
            raise ValueError("a parent cannot be younger than its child")
        if arc.z != 1:
            raise ValueError("the input network must have unit length transforms")
        if denominator % arc.D != 0:
            raise ValueError("the common denominator must be divisible by the arc denominator")
        z = Q(1)
        for gap in gaps[lo:hi]:
            z *= gap ** (denominator // arc.D)
        return Arc(arc.parent, z, arc.D, arc.mu)

    return Network(tuple(Node(dated(i, row.first), dated(i, row.second), row.gamma)
                         for i, row in enumerate(net.rows)), net.D, net.mu)


def trio(h, k, y, g):
    """Sample B enters the hybrid. It chooses the A side with probability g."""
    x = h*k
    return Network((Node(Arc(4, x)), Node(Arc(3, h)), Node(Arc(5, x)),
                    Node(Arc(4, k), Arc(5, k), g), Node(Arc(6, y)), Node(Arc(6, y))))


def tree(pair, x, y):
    """Clocked three-sample tree with cherry pair and internal transform y."""
    if len(set(pair)) != 2 or not set(pair) <= set(range(3)):
        raise ValueError("invalid cherry")
    return Network(tuple(Node(Arc(3, x) if i in pair else Arc(4, x*y))
                         for i in range(3)) + (Node(Arc(4, y)),))
