"""MSNC topology likelihoods with rational parameters and random bits.

Vertices have consecutive indices from tips toward the root. Each parent list
puts the parent with probability gamma first. A topology is a frozenset of
clades, including the singletons and the whole leaf set.
"""

from fractions import Fraction
from math import ceil, comb, factorial, prod
from random import SystemRandom


class Cutoff(Exception):
    """The next draw would exceed the bit budget of this replicate."""


class Bits:
    """Charge every requested bit, including bits discarded by rejection."""

    def __init__(self, rng, cap=None):
        self.rng = rng
        self.cap = cap
        self.used = 0

    def draw(self, n):
        if self.cap is not None and self.used + n > self.cap:
            raise Cutoff
        self.used += n
        return self.rng.getrandbits(n)

    def below(self, n):
        if n <= 0:
            raise ValueError("the integer range is empty")
        if n == 1:
            return 0
        width = (n - 1).bit_length()
        while True:
            value = self.draw(width)
            if value < n:
                return value

    def coin(self, p):
        return self.below(p.denominator) < p.numerator


def rational(value):
    if not isinstance(value, (int, Fraction)):
        raise TypeError("use an integer or Fraction")
    return Fraction(value)


def probability(value):
    p = rational(value)
    if not 0 <= p <= 1:
        raise ValueError("probability or score outside [0,1]")
    return p


def tolerance(value):
    p = rational(value)
    if not 0 < p < 1:
        raise ValueError("tolerance outside (0,1)")
    return p


def poisson(bits, a):
    """Poisson(a) by geometric proposals, for a in [0,1]."""
    a = rational(a)
    if not 0 <= a <= 1:
        raise ValueError("Poisson block mean outside [0,1]")
    while True:
        k = 0
        while bits.draw(1):
            k += 1
        if bits.coin((2 * a) ** k / (2 * factorial(k))):
            return k


def tick(bits, slots, live, clades):
    """Each live unordered pair has probability 1 / binom(slots,2)."""
    i = bits.below(slots)
    j = bits.below(slots - 1)
    if j >= i:
        j += 1
    if i < len(live) and j < len(live):
        if i > j:
            i, j = j, i
        live[i] |= live.pop(j)
        clades.add(live[i])


def branch(bits, live, clades, remaining):
    """Keep the proposal rate fixed within a block and thin after mergers."""
    while len(live) > 1 and remaining > 0:
        slots = len(live)
        rate = comb(slots, 2)
        duration = min(remaining, Fraction(1, rate))
        count = poisson(bits, rate * duration)
        for _ in range(count):
            if len(live) == 1:
                break
            tick(bits, slots, live, clades)
        remaining -= duration


class Network:
    """Tree vertices can have multifurcations. Tips get one lineage each."""

    def __init__(self, parents, tips, lengths):
        self.parents = tuple(map(tuple, parents))
        self.tips = dict(tips)
        self.lengths = {edge: rational(t) for edge, t in lengths.items()}
        self.retics = set()
        self.root = len(self.parents) - 1
        edges = set()
        children = [0] * len(self.parents)
        if self.root < 1 or self.parents[self.root]:
            raise ValueError("expected a terminal root with children")
        for v, above in enumerate(self.parents[:-1]):
            if len(above) not in (1, 2) or len(set(above)) != len(above):
                raise ValueError("invalid parent list")
            if len(above) == 2:
                self.retics.add(v)
            for p in above:
                if not isinstance(p, int) or not v < p <= self.root:
                    raise ValueError("parents must have larger indices")
                edges.add((v, p))
                children[p] += 1
        leaves = {v for v, degree in enumerate(children) if not degree}
        if set(self.tips) != leaves or len(set(self.tips.values())) != len(leaves):
            raise ValueError("tip labels must be bijective")
        if {v for v in range(self.root) if children[v] == 1} != self.retics:
            raise ValueError("a nonroot vertex has one child exactly at reticulations")
        if set(self.lengths) != edges or any(t < 0 for t in self.lengths.values()):
            raise ValueError("specify a nonnegative duration on every edge")

    def inheritance(self, gamma):
        if set(gamma) != self.retics:
            raise ValueError("specify inheritance on exactly the reticulations")
        return {v: probability(p) for v, p in gamma.items()}

    def sample(self, bits, gamma):
        """Draw one full genealogy, without testing against the observation."""
        return self._sample(bits, self.inheritance(gamma))

    def _sample(self, bits, gamma):
        waiting = [[] for _ in self.parents]
        clades = set()
        for v, label in self.tips.items():
            leaf = frozenset((label,))
            waiting[v].append(leaf)
            clades.add(leaf)
        for v, above in enumerate(self.parents[:-1]):
            groups = [waiting[v]]
            if len(above) == 2:
                groups = [[], []]
                for lineage in waiting[v]:
                    groups[0 if bits.coin(gamma[v]) else 1].append(lineage)
            for p, live in zip(above, groups):
                branch(bits, live, clades, self.lengths[v, p])
                waiting[p].extend(live)
        live = waiting[self.root]
        while len(live) > 1:
            tick(bits, len(live), live, clades)
        return frozenset(clades)

    def bit_bound(self, gamma):
        """Upper bound on expected bit requests for one untruncated draw."""
        n = len(self.tips)
        d = 1 + n*n + max(x.denominator.bit_length()
                          for x in (*self.lengths.values(), *gamma.values()))
        blocks = len(self.lengths) * (2*n + 1)
        return blocks * (40 + 8*d + 4*n) + 2*d*n*len(gamma) + 4*n*n


def logarithm_bound(x):
    """Integer upper bound on ln(x), for x >= 1."""
    return (ceil(x) - 1).bit_length()


def estimate(network, loci, epsilon, delta, *, rng=None):
    """Additive estimate of the score product using one batch per replicate.

    Each locus is a pair (gamma, score), with rational inheritance and a
    deterministic [0,1]-valued rational score of the sampled clade family.
    """
    eps = tolerance(epsilon)
    fail = tolerance(delta)
    rng = SystemRandom() if rng is None else rng
    loci = [(network.inheritance(g), score) for g, score in loci]
    if not loci:
        return Fraction(1)
    s = ceil(2 * logarithm_bound(2 / fail) / eps**2)
    cap = ceil(2 * sum(network.bit_bound(g) for g, _ in loci) / eps)
    total = Fraction(0)
    for _ in range(s):
        bits = Bits(rng, cap)
        try:
            total += prod(probability(score(network._sample(bits, gamma)))
                          for gamma, score in loci)
        except Cutoff:
            pass
    return total / s


def relative(network, loci, zeta, delta, p_star, *, rng=None):
    """Relative error for a product, given a positive lower bound per factor."""
    z = tolerance(zeta)
    fail = tolerance(delta)
    floor = probability(p_star)
    if not floor:
        raise ValueError("each factor needs a positive lower bound")
    rng = SystemRandom() if rng is None else rng
    loci = [(network.inheritance(g), score) for g, score in loci]
    if not loci:
        return Fraction(1)
    a = z / (2 * len(loci))
    s = ceil(24 * logarithm_bound(2 * len(loci) / fail) / (a*a*floor))
    result = Fraction(1)
    for gamma, score in loci:
        cap = ceil(2 * network.bit_bound(gamma) / (a*floor))
        total = Fraction(0)
        for _ in range(s):
            try:
                total += probability(score(network._sample(Bits(rng, cap), gamma)))
            except Cutoff:
                pass
        result *= total / s
    return result
