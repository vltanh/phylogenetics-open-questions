"""Positive Bernstein pruning with rational uniformization lower bounds."""
from collections import defaultdict
from fractions import Fraction as F
from math import comb


def choose(n, r):
    return comb(n, r) if 0 <= r <= n else 0


def multiply(left, right, cap):
    """Multiply mixtures of Bernstein coefficient vectors, killing over-cap degrees."""
    result = {}
    for n, c in left.items():
        for m, d in right.items():
            if n + m > cap:
                continue
            out = result.setdefault(n + m, [F(0)] * (n + m + 1))
            for i, a in enumerate(c):
                for j, b in enumerate(d):
                    fraction = F(comb(n, i) * comb(m, j), comb(n + m, i + j))
                    out[i + j] += a * b * fraction
    return result


def convolve_degrees(left, right, cap):
    """Multiply degree masses while applying the same kill rule."""
    out = defaultdict(F)
    for n, a in left.items():
        for m, b in right.items():
            if n + m <= cap:
                out[n + m] += a * b
    return dict(out)


def mutate(c, bit):
    n = len(c) - 1
    out = []
    for j in range(n + 1):
        count = (n-j) if bit else j
        weight = F(count, n)
        out.append((1-weight)*c[j] + (weight*c[j+2*bit-1] if count else 0))
    return out


def coalesce(c, arity):
    parent = len(c) - arity
    return [(1-F(j, parent))*c[j] + F(j, parent)*c[j+arity-1]
            for j in range(parent+1)]


def select(c, parent_colors):
    """Replace a queried line by parents with the supplied red-outcome probabilities."""
    m = len(parent_colors) - 1
    new_degree = len(c) + m - 2
    out = [F(0)] * (new_degree + 1)
    for j in range(new_degree + 1):
        for red, prob in enumerate(parent_colors):
            arrangements = choose(j, red) * choose(new_degree-j, m-red)
            if arrangements:
                out[j] += F(arrangements, comb(new_degree, m)) * (
                    (1-prob)*c[j-red] + prob*c[j-red+1])
    return out


def exp_neg_lower(x, order=13):
    """Rational lower bound on exp(-x), by argument halving and an odd Taylor sum."""
    x = F(x)
    if x < 0 or order < 1 or order % 2 == 0:
        raise ValueError('Expected a nonnegative argument and a positive odd Taylor order')
    exponent = 1
    while x > 1:
        x /= 2
        exponent *= 2
    term = value = F(1)
    for k in range(1, order + 1):
        term *= -x / k
        value += term
    return value ** exponent


class Edge:
    """Finite degree-cap operator for an atomic Lambda measure and selection rules."""

    def __init__(self, cap, duration, mutation, lambda_atoms, selection):
        self.cap = cap
        self.duration = F(duration)
        mutation = tuple(map(F, mutation))
        lambda_atoms = tuple((F(z), F(mass)) for z, mass in lambda_atoms)
        selection = tuple((F(rate), tuple(map(F, probabilities)))
                          for rate, probabilities in selection)
        if cap < 0 or self.duration < 0:
            raise ValueError('Expected a nonnegative degree cap and duration')
        if len(mutation) != 2 or any(rate < 0 for rate in mutation):
            raise ValueError('Expected nonnegative green and red mutation rates')
        if any(not 0 <= z <= 1 or mass < 0 for z, mass in lambda_atoms):
            raise ValueError('Expected nonnegative Lambda masses at frequencies in [0, 1]')
        for rate, probabilities in selection:
            if (rate < 0 or len(probabilities) < 3
                    or probabilities[0] != 0 or probabilities[-1] != 1
                    or any(not 0 <= p <= 1 for p in probabilities)):
                raise ValueError('Expected a nonnegative selection rate and a valid color rule')
        self.events = {}
        for n in range(cap + 1):
            events = []
            for bit, rate in enumerate(mutation):
                if n and rate:
                    events.append((n, n*rate, mutate, bit))
            for z, mass in lambda_atoms:
                for k in range(2, n+1):
                    rate = comb(n, k) * mass * z**(k-2) * (1-z)**(n-k)
                    if rate:
                        events.append((n-k+1, rate, coalesce, k))
            for rate, probabilities in selection:
                if n and rate:
                    events.append((n+len(probabilities)-2, n*rate, select, probabilities))
            self.events[n] = events
        self.rates = {n: sum(rate for _,rate,_,_ in items) for n,items in self.events.items()}
        self.clock = F(max(self.rates.values(), default=0))

    def step(self, message, degree_only):
        out = {}
        for n, c in message.items():
            self.add(out, n, c, 1-self.rates[n]/self.clock)
            for target, rate, transform, param in self.events[n]:
                if target <= self.cap:
                    self.add(out, target, c if degree_only else transform(c, param), rate/self.clock)
        return out

    @staticmethod
    def add(out, n, values, weight):
        dest = out.setdefault(n, [F(0)] * len(values))
        for j, value in enumerate(values):
            dest[j] += weight*value

    def propagate(self, message, steps=22, degree_only=False):
        """Keep a finite Poisson sum with an exact rational lower initial probability."""
        if steps < 0:
            raise ValueError('Expected a nonnegative Poisson cutoff')
        x = self.clock*self.duration
        if not x:
            return message
        step_weight = exp_neg_lower(x)
        if degree_only:
            message = {n:[value] for n,value in message.items()}
        output = {}
        for k in range(steps+1):
            for n,c in message.items():
                self.add(output,n,c,step_weight)
            if k < steps:
                step_weight *= x/(k+1)
                message = self.step(message, degree_only)
        if degree_only:
            return {n:c[0] for n,c in output.items()}
        return output


def integrate(message, moments):
    """Integrate via moments(n, j) = E[B(n,j)(root_frequency)]."""
    return sum(sum(value*moments(n,j) for j,value in enumerate(c))
               for n,c in message.items())
