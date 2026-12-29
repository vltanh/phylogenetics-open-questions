"""Exact whole-tree bin probabilities on a common log(2) grid."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod


def windows(tree, tips, k, divisor, overflow=None):
    """Decode rounded readings into intervals of true age in grid units."""
    labels = {leaf: 1 << i for i, leaf in enumerate(tips)}
    boxes = {}

    def visit(node):
        if isinstance(node, str):
            return labels[node]
        report, left, right = node
        a, b = visit(left), visit(right)
        if a & b:
            raise ValueError("Repeated leaf.")
        if report == "*":
            low, high = 0, None
        elif report == ">" and type(overflow) is int and overflow >= 0:
            low, high = (k+overflow)*divisor, None
        elif type(report) is int and report >= 0:
            low = 0 if not report else (k+report-1)*divisor
            high = (k+report)*divisor
        else:
            raise ValueError("Use nonnegative bin indices, * or > with overflow.")
        boxes[a | b] = low, high
        return a | b

    if visit(tree) != (1 << len(tips))-1:
        raise ValueError("The tree must span all named tips.")
    return boxes


def probability(tree, tips, *, k, hybrid, root, left, right, join, share, divisor,
                overflow=None):
    """Conditional probability of topology and age bins after k shared losses."""
    if not all(type(i) is int for i in (hybrid, k, divisor, root, left, right, join)):
        raise ValueError("Use integer ticks, losses, compression denominator and hybrid index.")
    if (not 0 < join < min(left, right) or not max(left, right) < root or hybrid not in range(3)
            or k < 0 or divisor < 2 or len(set(tips)) != len(tips) or len(tips) < 2):
        raise ValueError("Invalid network, shift or tip set.")
    g = F(share)
    if not 0 < g < 1:
        raise ValueError("An interior inheritance probability is required.")
    bins = windows(tree, tips, k, divisor, overflow)
    if any(high == 0 for low, high in bins.values()):
        return F(0)
    species = {"ABC"[(hybrid+i) % 3]: group for i, group in enumerate(("H", "R", "L"))}
    init = tuple(sorted((species[name[0]], 1 << i) for i, name in enumerate(tips)))
    ticks = sorted({0, root, left, right, join}
                   | {t for box in bins.values() for t in box if t is not None})

    def successors(state, start):
        degree = 0
        allowed = []
        for i, j in combinations(range(len(state)), 2):
            pop, a = state[i]
            other, b = state[j]
            if pop != other:
                continue
            degree += 1
            mask = a | b
            if mask not in bins:
                continue
            lo, hi = bins[mask]
            if start < lo or (hi is not None and start >= hi):
                continue
            remaining = [v for ix, v in enumerate(state) if ix not in (i, j)]
            allowed.append(tuple(sorted(remaining + [(pop, mask)])))
        return degree, allowed

    def routes(state, tick):
        if tick == join:
            marked = [mask for pop, mask in state if pop == "H"]
            others = [v for v in state if v[0] != "H"]
            for outcome in product("lr", repeat=len(marked)):
                chance = prod((g if p == "l" else 1-g for p in outcome), start=F(1))
                yield chance, tuple(sorted(others + list(zip(outcome, marked))))
            return
        mapping = {}
        if tick == left:
            mapping["l"] = "L"
        if tick == right:
            mapping["r"] = "R"
        if tick == root:
            mapping.update(L="*", R="*")
        yield F(1), tuple(sorted((mapping.get(pop, pop), m) for pop, m in state))

    @cache
    def final(state):
        if len(state) == 1:
            return F(1)
        degree, allowed = successors(state, ticks[-1])
        assert degree > 0
        return sum((final(child) for child in allowed), start=F(0)) / degree

    @cache
    def walk(i, state):
        if i == len(ticks)-1:
            return final(state)
        z = F(1, 2**(ticks[i+1]-ticks[i]))
        return sum((v * z**j for j, v in coefficients(i, state)), start=F(0))

    @cache
    def coefficients(i, state):
        degree, allowed = successors(state, ticks[i])
        result = defaultdict(F)
        result[degree] = sum(q * walk(i+1, child) for q, child in routes(state, ticks[i+1]))
        for child in allowed:
            for j, value in coefficients(i, child):
                assert j < degree
                part = value/(degree-j)
                result[j] += part
                result[degree] -= part
        return tuple((j, value) for j, value in result.items() if value)

    result = walk(0, init)
    assert 0 <= result <= 1
    return result


def truncate(observations, candidates, depth):
    """Candidates carry a prior mass, a geometric parameter and network keywords."""
    if depth < 1:
        raise ValueError("Truncation depth must be positive.")
    rows = []
    tail = F(0)
    for prior, rho, args in candidates:
        prior, rho = F(prior), F(rho)
        if not 0 < rho < 1 or prior < 0:
            raise ValueError("Invalid geometric parameter or prior.")
        mass = prior
        for tree, tips in observations:
            mass *= sum((1-rho)*rho**k*probability(tree, tips, k=k, **args)
                        for k in range(depth))
        tail += prior * len(observations) * rho**depth
        rows.append(mass)
    evidence = sum(rows)
    if not evidence:
        raise ValueError("No positive partial evidence. Check support or increase the depth.")
    return [u/evidence for u in rows], min(F(1), tail/evidence)


def metropolis(masses, proposal):
    """Finite transition matrix including the probability of a rejected proposal."""
    weights = list(map(F, masses))
    if any(w <= 0 for w in weights) or len(proposal) != len(weights):
        raise ValueError("Propose only among positive-weight hypotheses.")
    q = [list(map(F, row)) for row in proposal]
    if any(len(row) != len(weights) or sum(row) != 1 or min(row) < 0 for row in q):
        raise ValueError("Expected a row-stochastic proposal matrix.")
    matrix = []
    for i, x in enumerate(weights):
        row = [min(x*q[i][j], y*q[j][i])/x for j, y in enumerate(weights)]
        row[i] += 1-sum(row)
        matrix.append(row)
    return matrix
