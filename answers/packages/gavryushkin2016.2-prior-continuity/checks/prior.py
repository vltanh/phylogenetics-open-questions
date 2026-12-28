"""Exact-marginal continuous prior sampler; stdlib only.

Histories are supplied as external labels. Choose their requested probability
first, then a common product-Exp or product-Erlang(2) within-chamber law.
Floating point is used only by this practical sampler, not as a proof method.
"""
from bisect import bisect_right
from dataclasses import dataclass
from math import exp, isclose, prod
from random import Random

@dataclass
class ContinuousPrior:
    weights: tuple[float, ...]
    rates: tuple[float, ...]
    baseline: float | None = None

    def __post_init__(self):
        if not self.weights or any(w < 0 for w in self.weights):
            raise ValueError('weights must be nonnegative and nonempty')
        if not isclose(sum(self.weights), 1.0, rel_tol=1e-12, abs_tol=1e-12):
            raise ValueError('weights must sum to one')
        if not self.rates or any(a <= 0 for a in self.rates):
            raise ValueError('rates must be positive and nonempty')
        if self.baseline is None:
            self.baseline = min(self.weights) / 2
        if not (0 <= self.baseline <= min(self.weights)):
            raise ValueError('baseline outside admissible interval')
        self.cumulative = []
        s = 0.0
        for w in self.weights:
            s += w
            self.cumulative.append(s)
        self.cumulative[-1] = 1.0

    def density(self, history, gaps):
        if len(gaps) != len(self.rates) or any(t < 0 for t in gaps):
            return 0.0
        g = prod(a * exp(-a * t) for a, t in zip(self.rates, gaps))
        r = g * prod(a * t for a, t in zip(self.rates, gaps))
        return self.baseline * g + (self.weights[history] - self.baseline) * r

    def sample(self, rng=None):
        rng = rng or Random()
        h = bisect_right(self.cumulative, rng.random())
        # Zero-weight histories cannot be selected by bisect_right.
        common = rng.random() < self.baseline / self.weights[h]
        gaps = tuple(rng.expovariate(a) + (0.0 if common else rng.expovariate(a))
                     for a in self.rates)
        return h, gaps
