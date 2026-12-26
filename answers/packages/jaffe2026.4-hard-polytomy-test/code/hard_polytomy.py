"""Fold scores and significance inversion for a certified empirical BHV mean."""

from collections import defaultdict
from fractions import Fraction
from math import exp, fsum, inf, isfinite, log, log1p, sqrt


def confidence_radius(n, support_radius, failure):
    """Bound the BHV distance between empirical and population means."""
    if n < 1 or not (0 < support_radius < inf) or not (0 < failure < 1):
        raise ValueError("positive sample size, radius, and failure in (0, 1) required")
    return ((sqrt(8) + sqrt(-2 * log(failure))) / sqrt(n)) * support_radius


def resolve_trifurcation(face, leaves):
    """Return its three refinements or None when the topology is not codimension one."""
    if len(leaves) < 3 or len(face) != len(leaves) - 3:
        return None
    if any(not (2 <= len(a) and a < leaves) for a in face):
        return None
    if any(a & b and not (a <= b or b <= a) for a in face for b in face):
        return None
    nodes = set(face) | {leaves} | {frozenset((leaf,)) for leaf in leaves}
    children = defaultdict(list)
    for node in nodes - {leaves}:
        parent = min((superset for superset in nodes if node < superset), key=len)
        children[parent].append(node)
    trifurcations = [blocks for blocks in children.values() if len(blocks) == 3]
    if len(trifurcations) != 1 or any(len(x) not in (2, 3) for x in children.values()):
        return None
    a, b, c = sorted(trifurcations[0], key=lambda node: sorted(node))
    return a | b, a | c, b | c


class FoldTest:
    """A streaming fold table with an external certified empirical mean."""

    def __init__(self, leaves, support_radius, localization_fraction=0.5, fixed_face=None):
        self.leaves = frozenset(leaves)
        if (len(self.leaves) < 3 or not (0 < support_radius < inf)
                or not (0 < localization_fraction < 1)):
            raise ValueError("at least three leaves, positive radius and valid split required")
        self.fixed_face = None if fixed_face is None else frozenset(fixed_face)
        if self.fixed_face is not None and resolve_trifurcation(self.fixed_face, self.leaves) is None:
            raise ValueError("fixed face must have exactly one trifurcation")
        self.support_radius = Fraction(support_radius)
        self.fraction = localization_fraction
        self.totals = defaultdict(Fraction)
        self.n = 0
        self.running_log_level = 0.0

    def add(self, tree):
        """Consume one BHV clade mapping, promised to obey the support bound."""
        if any(not (2 <= len(clade) and clade < self.leaves)
               or not isfinite(value) or value < 0 for clade, value in tree.items()):
            raise ValueError("invalid clade or length")
        support = [clade for clade, value in tree.items() if value > 0]
        if any(a & b and not (a <= b or b <= a) for a in support for b in support):
            raise ValueError("incompatible positive clades")
        lengths = {clade: Fraction(value) for clade, value in tree.items()}
        if sum(value**2 for value in lengths.values()) > self.support_radius**2:
            raise ValueError("sample outside the stated support radius")
        for clade, value in lengths.items():
            self.totals[clade] += value
        self.n += 1

    def folds(self, resolution):
        lengths = [self.totals.get(clade, 0) for clade in resolution]
        length_sum = sum(lengths)
        return tuple(2 * value - length_sum for value in lengths)

    def log_mixture(self, folded_sum):
        # Growing prefixes retain each fixed positive-weight tilt eventually.
        scaled = float(Fraction(folded_sum) / self.support_radius)
        terms = []
        for k in range(1 + self.n.bit_length()):
            fraction = 2.0 ** (-k)
            terms.append(-fraction * scaled - self.n * fraction**2 / 2
                         - log((k + 1) * (k + 2)))
        largest = max(terms)
        return largest + log(fsum(exp(term - largest) for term in terms))

    def select(self, approximate_mean, error, alpha):
        """Derive a candidate from the edge-length certificate at a fixed level."""
        self._check_query(error)
        if not (0 < alpha < 1):
            raise ValueError("test level must lie in (0, 1)")
        log_failure = log(self.fraction) + log(alpha) - log(self.n) - log(self.n + 1)
        limit = (sqrt(8) + sqrt(-2 * log_failure)) / sqrt(self.n)
        face = frozenset(clade for clade, length in approximate_mean.items()
                         if (Fraction(length) - Fraction(error)) / self.support_radius > limit)
        return face if resolve_trifurcation(face, self.leaves) is not None else None

    def _check_query(self, error):
        if not self.n or not isfinite(error) or error < 0:
            raise ValueError("observations and nonnegative finite solver error required")

    def evaluate(self, face, approximate_mean, error=0.0):
        """Return the attained significance level given a certified approximate mean."""
        return exp(self.evaluate_log(face, approximate_mean, error))

    def evaluate_log(self, face, approximate_mean, error=0.0):
        """Return the log significance level and update the running minimum."""
        self._check_query(error)
        if self.fixed_face is not None and face != self.fixed_face:
            raise ValueError("requested face differs from the prespecified face")
        resolution = resolve_trifurcation(face, self.leaves)
        if resolution is None:
            raise ValueError("face must have exactly one trifurcation")
        if face:
            margin = min(Fraction(approximate_mean.get(clade, 0)) for clade in face) - Fraction(error)
            if margin <= 0:
                return 0.0
            v = float(margin / self.support_radius) * sqrt(self.n) - sqrt(8)
            if not isfinite(v) or v <= 0:
                return 0.0
            loc = log(self.n) + log(self.n + 1) - log(self.fraction) - v * v / 2
        else:
            loc = -inf
        faces = 1 if self.fixed_face is not None else len(self.leaves) - 2
        fold = log(faces) - log1p(-self.fraction) - min(
            self.log_mixture(score) for score in self.folds(resolution))
        level = min(0.0, max(loc, fold))
        self.running_log_level = min(self.running_log_level, level)
        return level
