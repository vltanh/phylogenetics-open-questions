"""Local BHV normal projections and streaming trifurcation resolution."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import comb, exp, fsum, log, log1p


def compatible(a, b):
    return not (a & b) or a <= b or b <= a


@dataclass(frozen=True)
class NormalFactor:
    node: frozenset
    children: tuple

    def project(self, observation):
        """Map rooted refinements to clades on child-block indices."""
        result = {}
        for clade, length in observation.items():
            if length <= 0 or not clade < self.node:
                continue
            intersects = tuple(i for i, block in enumerate(self.children) if clade & block)
            if (2 <= len(intersects) < len(self.children)
                    and all(self.children[i] <= clade for i in intersects)):
                result[frozenset(intersects)] = length
        return result

    def embed(self, local_clade):
        return frozenset().union(*(self.children[i] for i in local_clade))

    def triplet_resolutions(self):
        a, b, c = self.children
        return a | b, a | c, b | c


def normal_factors(leaves, scaffold):
    """Build child-block factors of an internal rooted clade hierarchy."""
    leaves, scaffold = frozenset(leaves), frozenset(scaffold)
    if len(leaves) < 3 or any(not (2 <= len(a) and a < leaves) for a in scaffold):
        raise ValueError("invalid proper clade in a rooted scaffold")
    if any(not compatible(a,b) for a,b in combinations(scaffold, 2)):
        raise ValueError("incompatible scaffold clades")
    nodes = set(scaffold) | {leaves} | {frozenset((x,)) for x in leaves}
    children = defaultdict(list)
    for node in nodes - {leaves}:
        parent = min((ancestor for ancestor in nodes if node < ancestor), key=len)
        children[parent].append(node)
    def order(clade):
        return (len(clade), tuple(sorted(clade)))
    return tuple(NormalFactor(node, tuple(sorted(branches, key=order)))
                 for node, branches in sorted(children.items(), key=lambda x: order(x[0]))
                 if len(branches) >= 3)


class TripodTopology:
    """Exact fold sign estimator for a known rooted scaffold of binary/ternary vertices."""

    def __init__(self, leaves, scaffold):
        self.leaves = frozenset(leaves)
        self.scaffold = frozenset(scaffold)
        self.factors = normal_factors(self.leaves, self.scaffold)
        if any(len(factor.children) != 3 for factor in self.factors):
            raise ValueError("tripod estimator requires binary or ternary scaffold vertices")
        self.resolutions = tuple(factor.triplet_resolutions() for factor in self.factors)
        self.totals = {clade: 0 for factor in self.resolutions for clade in factor}
        self.n = 0

    def add(self, observation):
        """Consume a valid rooted BHV clade map."""
        active = {}
        for clade, length in observation.items():
            if not (2 <= len(clade) and clade < self.leaves):
                raise ValueError("invalid BHV clade")
            try:
                exact_length = Fraction(length)
            except (ValueError, TypeError, OverflowError) as error:
                raise ValueError("invalid BHV edge length") from error
            if exact_length < 0:
                raise ValueError("invalid BHV edge length")
            if exact_length > 0:
                active[clade] = exact_length
        if any(not compatible(a, b) for a, b in combinations(active, 2)):
            raise ValueError("incompatible observed clades")
        for clade, length in active.items():
            if clade in self.totals:
                self.totals[clade] += length
        self.n += 1

    def fold_sums(self):
        for factor in self.resolutions:
            scores = tuple(self.totals[clade] for clade in factor)
            total = sum(scores)
            yield tuple(2 * score - total for score in scores)

    def topology(self):
        if self.n < 1:
            raise ValueError("at least one observation required")
        return self.scaffold | {
            clade
            for factor, scores in zip(self.resolutions, self.fold_sums())
            for clade, score in zip(factor, scores)
            if score > 0
        }


def tripod_anytime_bound(n, support_bounds, margins, collapsed):
    """Fold-only error bound for every later sample size on a known scaffold."""
    if n < 1 or not (len(support_bounds) == len(margins) == len(collapsed)):
        raise ValueError("positive sample size and aligned per-factor inputs required")
    if any(not (0 < g <= r) for r, g in zip(support_bounds, margins)):
        raise ValueError("each gap must be positive and within its support radius")
    return min(1.0, fsum((3 if sticky else 1) * exp(-n * (g/r)**2 / 2)
                         for r, g, sticky in zip(support_bounds, margins, collapsed)))


def product_family_risk(n, factors, gap_over_radius):
    """Exact risk using rational arithmetic for the benchmark product experiment."""
    q = Fraction(gap_over_radius)
    if n < 0 or factors < 1 or not (0 < q <= Fraction(1,3)):
        raise ValueError("invalid product-family parameters")
    p = (1+q)/2
    error = sum((comb(n,k)*p**k*(1-p)**(n-k) for k in range((n+1)//2)), Fraction())
    if n%2 == 0:
        error += Fraction(comb(n,n//2),2) * (p*(1-p))**(n//2)
    return error, 1-(1-error)**factors


def directional_cover_log_size(arity, radius, margin):
    """Log cover size in the arbitrary-polytomy error bound."""
    if arity < 3 or not (0 < margin <= radius):
        raise ValueError("arity >=3 and positive gap within radius required")
    return fsum(log(k) for k in range(3,2*arity-2,2)) + (arity-2)*log1p(8*radius/margin)
