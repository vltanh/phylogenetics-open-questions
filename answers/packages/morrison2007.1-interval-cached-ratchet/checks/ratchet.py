"""Certified strict ascent and cross-weight likelihood bounds."""
from fractions import Fraction
from math import lcm, prod


def weight_score(weights, entries):
    return prod(value ** count for count, value in zip(weights, entries))


def power_bound(weights, caps, certificate):
    """Using common probability denominators, return (U,d) with score**d <= U."""
    power = lcm(*(share.denominator for share, _, _ in certificate))
    residual = [power * weight for weight in weights]
    factors = []
    for share, old_weights, upper_bound in certificate:
        exponent = int(power * share)
        assert exponent >= 0
        factors.append(upper_bound ** exponent)
        residual = [r - exponent * old for r, old in zip(residual, old_weights)]
    assert all(r >= 0 for r in residual)
    return prod(factors) * weight_score(residual, caps), power


class Search:
    """Steepest strict topology ascent with stable index tie-breaking."""

    def __init__(self, adjacent, vectors, caps, *, screen=True, reuse=True):
        self.adjacent, self.vectors, self.caps = adjacent, vectors, caps
        self.screen, self.reuse = screen, reuse
        self.known = [{} for rows in vectors]
        self.finished = {}
        self.evaluations = 0
        self.screened = 0
        self.reused_suffixes = 0

    def exact(self, t, weights):
        if self.reuse and weights in self.known[t]:
            return self.known[t][weights]
        self.evaluations += 1
        score = max(weight_score(weights, row) for row in self.vectors[t])
        self.known[t][weights] = score
        return score

    def dominated(self, t, weights, incumbent, initial):
        for old_weights, old_bound in self.known[t].items():
            scale = min((Fraction(new, old)
                         for new, old in zip(weights, old_weights) if old), default=Fraction(0))
            bound, power = power_bound(weights, self.caps[t], [(scale, old_weights, old_bound)])
            if bound <= initial ** power or (bound, -t) <= (incumbent[0] ** power, incumbent[1]):
                return True
        return False

    def successor(self, start, weights):
        initial = self.exact(start, weights)
        best = initial, -start
        for t in self.adjacent[start]:
            if self.screen and weights not in self.known[t] and self.dominated(t, weights, best, initial):
                self.screened += 1
                continue
            score = self.exact(t, weights)
            if score > initial:
                best = max(best, (score, -t))
        return -best[1]

    def climb(self, start, weights, cap):
        visited = []
        while cap:
            state = weights, start, cap
            if self.reuse and state in self.finished:
                self.reused_suffixes += 1
                start = self.finished[state]
                break
            visited.append(state)
            child = self.successor(start, weights)
            if child == start:
                break
            start = child
            cap -= 1
        if self.reuse:
            self.finished.update({state: start for state in visited})
        return start
