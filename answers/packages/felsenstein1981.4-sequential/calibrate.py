"""Exact parsimony thresholds, crossing probabilities and finite tree calibration."""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
import json
import sys


def frequencies(pi):
    pi = tuple(map(F, pi))
    if min(pi) < 0 or sum(pi) != 1:
        raise ValueError("Supply nonnegative frequencies of sum one")
    return pi


def rates(pi):
    pi = frequencies(pi)
    wrong = sum(x*x*(1-x) for x in pi)
    varying = 1-sum(x**3 for x in pi)
    return wrong, wrong/varying if varying else None


def cutoff(n, b, alpha):
    """Smallest positive h with upper binomial tail at h at most alpha."""
    b, alpha = F(b), F(alpha)
    if n < 0 or not 0 <= b <= 1 or not 0 < alpha < 1:
        raise ValueError("Invalid tail parameters")
    if b == 1:
        return n+1
    a, m = b.as_integer_ratio()
    total = m**n
    term = cdf = (m-a)**n
    k = 0
    while alpha.denominator*(total-cdf) > alpha.numerator*total:
        term = term*(n-k)*a//((k+1)*(m-a))
        cdf += term
        k += 1
    return k+1


def crossing(b, schedule):
    """Remove a trajectory on the first crossing."""
    b = F(b)
    if not 0 <= b <= 1:
        raise ValueError("Invalid probability")
    alive = [F(1)]
    for h in schedule:
        if h < 1:
            raise ValueError("Margins must be positive")
        alive = [(1-b)*x+b*y for x, y in zip(alive+[0], [0]+alive)][:h]
    return 1-sum(alive)


def boundary(b, alpha, u=2):
    """Generate the geometric boundary for successive looks."""
    b, alpha, u = map(F, (b, alpha, u))
    if not 0 <= b <= 1 or not 0 < alpha < 1 or u <= 1:
        raise ValueError("Invalid boundary parameters")
    target, cover, h = F(1), alpha, 0
    while True:
        target *= 1-b+b*u
        while cover < target:
            h += 1
            cover *= u
        yield h


def increment(a, b, c, d):
    """Rival support minus true support on the displayed split ab|cd."""
    if a == b and c == d and a != c:
        return -1, -1
    return int(a == c and b == d and a != b), int(a == d and b == c and a != b)


def cut_partitions(edges, tips):
    """Enumerate leaf partitions from cuts on a supplied tree."""
    for mask in product((False, True), repeat=len(edges)):
        ids = {v: v for edge in edges for v in edge}
        for (u, v), cut in zip(edges, mask):
            if not cut:
                a, b = ids[u], ids[v]
                ids = {k: a if t == b else t for k, t in ids.items()}
        groups = {}
        yield tuple(groups.setdefault(ids[i], len(groups)) for i in tips)


def kernels(edges, tips, quartets, pi, varying=False):
    """Each quartet is ordered with the generating split first."""
    pi = frequencies(pi)
    lookup = {v: i for i, v in enumerate(tips)}
    for part in set(cut_partitions(edges, tips)):
        dist = defaultdict(F)
        for colors in product(range(len(pi)), repeat=1+max(part)):
            if varying and len(set(colors)) == 1:
                continue
            weight = prod(pi[z] for z in colors)
            if weight:
                row = tuple(colors[g] for g in part)
                delta = tuple(a for q in quartets for a in increment(*(row[lookup[i]] for i in q)))
                dist[delta] += weight
        mass = sum(dist.values())
        if mass:
            yield {step: v/mass for step, v in dist.items()}


def joint(edges, tips, quartets, pi, schedule, varying=False):
    """Worst crossing probability over predictable edge laws on a fixed tree."""
    actions = list(kernels(edges, tips, quartets, pi, varying))
    if not actions or not quartets or any(h < 1 for h in schedule):
        raise ValueError("Check the quartets, retention probability and margins")

    @lru_cache(None)
    def risk(t, state):
        if t == len(schedule):
            return F(0)

        def after(step):
            new = tuple(a+b for a, b in zip(state, step))
            return F(1) if max(new) >= schedule[t] else risk(t+1, new)

        return max(sum(w*after(step) for step, w in law.items()) for law in actions)

    return risk(0, (0, 0)*len(quartets))


def evaluate(pi, n, alpha="1/20", varying=False, schedule=None):
    b = rates(pi)[int(varying)]
    if b is None:
        raise ValueError("No variation is possible")
    result = dict(probability=b, fixed_cutoff=cutoff(n, b, alpha))
    if schedule is not None:
        result["crossing"] = crossing(b, schedule)
    return result


if __name__ == "__main__":
    json.dump(evaluate(**json.load(sys.stdin)), sys.stdout, default=str)
    print()
