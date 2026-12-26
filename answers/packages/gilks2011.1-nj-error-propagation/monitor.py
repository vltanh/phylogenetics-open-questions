"""Constant-arithmetic-cost uncertainty sidecar for a supplied NJ merge history.

All statistical values refer to a history fixed independently of the errors.
They are not post-selection variance estimates conditional on an observed NJ tree.
"""
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Cluster:
    q: Fraction = Fraction(1)
    v: Fraction = Fraction(0)
    composite: bool = False

    def join(self, other):
        return Cluster((self.q + other.q) / 4, self.q * other.q / 4, True)

    def input_error_factor(self, other):
        return 1 + Fraction(self.composite + other.composite, 2)

    def normalized_variance(self, other):
        """Exact for uncorrelated input pair errors of common unit variance."""
        return self.q * other.q + self.v + other.v

    def normalized_variance_cap(self, other, rho):
        """Bound for marginal variance <=1 and absolute covariance <=rho."""
        rho = Fraction(rho)
        if not 0 <= rho <= 1:
            raise ValueError('rho must be in [0, 1]')
        return ((1-rho)*self.normalized_variance(other)
                + rho*self.input_error_factor(other)**2)


class Monitor:
    def __init__(self, labels):
        labels = list(labels)
        if len(set(labels)) != len(labels):
            raise ValueError('labels must be distinct')
        self.active = {label: Cluster() for label in labels}

    def merge(self, left, right, new):
        if left == right:
            raise ValueError('merge endpoints must differ')
        if new in self.active:
            raise ValueError('new label must be fresh')
        result = self.active[left].join(self.active[right])
        del self.active[left]
        del self.active[right]
        self.active[new] = result
        return result

    def variance(self, left, right):
        if left == right:
            raise ValueError('distance endpoints must differ')
        return self.active[left].normalized_variance(self.active[right])


if __name__ == '__main__':
    m = Monitor(range(6))
    m.merge(0, 1, 'a')
    m.merge(2, 3, 'b')
    m.merge('a', 'b', 'balanced4')
    print('Before:', m.variance('balanced4', 4))
    m.merge('balanced4', 5, 'comb_extension')
    print('After: ', m.variance('comb_extension', 4))
