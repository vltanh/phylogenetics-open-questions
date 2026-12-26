"""Paired branch moments for a finite neutral species tree."""

from itertools import combinations
from math import isfinite

import numpy as np
from scipy.sparse import bmat, coo_matrix, csr_matrix, diags
from scipy.sparse.linalg import expm_multiply, splu
from scipy.optimize import brentq


def _moves(state, rates, rho, full):
    for i, (pop, a, b) in enumerate(state):
        if a and b and rho:
            rest = state[:i] + state[i+1:]
            yield tuple(sorted(rest + ((pop, a, 0), (pop, 0, b)))), rho/2
    for i, j in combinations(range(len(state)), 2):
        pop, a, b = state[i]
        other, c, d = state[j]
        if pop != other:
            continue
        rest = state[:i] + state[i+1:j] + state[j+1:]
        x, y = a | c, b | d
        if x == full:
            x = 0
        if y == full:
            y = 0
        if x or y:
            rest += ((pop, x, y),)
        yield tuple(sorted(rest)), rates[pop]


def _generator(incoming, rates, rho, full):
    states = sorted(set(incoming))
    index = {s: i for i, s in enumerate(states)}
    rows, cols, data = [], [], []
    i = 0
    while i < len(states):
        for dest, rate in _moves(states[i], rates, rho, full):
            if dest not in index:
                index[dest] = len(states)
                states.append(dest)
            rows.extend((i, i))
            cols.extend((index[dest], i))
            data.extend((rate, -rate))
        i += 1
    return states, coo_matrix((data, (rows, cols)), shape=(i, i)).tocsr()


def _past(q, f, g, states, duration, boundary):
    n = len(states)
    if duration is None:
        active = np.array([bool(s) for s in states])
        out = np.zeros((n, 3))
        if active.any():
            solve = splu(-q[active][:, active].tocsc()).solve
            u, v = solve(f[active]), solve(g[active])
            out[active] = np.column_stack((u, v, solve(f[active]*v + g[active]*u)))
        return out
    op = bmat([[q, None, None, csr_matrix(f[:, None])],
               [None, q, None, csr_matrix(g[:, None])],
               [diags(g), diags(f), q, None],
               [None, None, None, csr_matrix((1, 1))]], format="csr")
    init = np.append(boundary.T.ravel(), 1.)
    return expm_multiply(duration*op, init)[:-1].reshape(3, n).T


def moments(samples, epochs, rho, left, right=None):
    """Return left mean, right mean and between-site covariance.

    Samples have population names in bit order. Epochs run into the past.
    Each is (duration, pair rates by population, parent by population).
    The root has duration None and no parents. A reward takes the epoch
    index and a sorted tuple of (population, descendant mask) pairs.
    At a marginal MRCA that reward stops.
    """
    if len(samples) < 2 or not epochs or not isfinite(rho) or rho < 0:
        raise ValueError("invalid samples, epochs or recombination parameter")
    if right is None:
        right = left
    full = (1 << len(samples)) - 1
    start = tuple(sorted((p, 1 << i, 1 << i) for i, p in enumerate(samples)))
    incoming = [start]
    history = []
    for i, (duration, rates, parents) in enumerate(epochs):
        if any(v <= 0 or not isfinite(v) for v in rates.values()):
            raise ValueError("pair rates must be finite and positive")
        if any(p not in rates for state in incoming for p, _, _ in state):
            raise ValueError("missing population")
        if i == len(epochs)-1:
            if duration is not None or len(rates) != 1 or parents:
                raise ValueError("expected an infinite, panmictic root")
        elif duration is None or not isfinite(duration) or duration < 0 or set(parents) != set(rates):
            raise ValueError("invalid finite epoch")
        states, q = _generator(incoming, rates, rho, full)

        def vector(reward, locus):
            def value(state):
                marginal = tuple(sorted((row[0], row[locus]) for row in state if row[locus]))
                return reward(i, marginal) if marginal else 0.
            return np.array([value(s) for s in states], dtype=float)

        dest = [tuple(sorted((parents[p], a, b) for p, a, b in s)) for s in states] if parents else []
        history.append((q, vector(left, 1), vector(right, 2), states, duration, dest))
        incoming = dest
    remaining = {}
    for q, f, g, states, duration, dest in reversed(history):
        boundary = np.array([remaining[z] for z in dest])
        remaining = dict(zip(states, _past(q, f, g, states, duration, boundary)))
    u, v, w = remaining[start]
    return float(u), float(v), float(w-u*v)


def branch(mask, epoch=None, population=None):
    """Length of the clade edge, optionally restricted in time or space."""
    def reward(i, marginal):
        if epoch is not None and epoch != i:
            return 0.
        return sum(m == mask and (population is None or population == p)
                   for p, m in marginal)
    return reward


def crossing(samples, epochs, reward, theta=0.5, *, max_rho=1e5):
    """Solve for the scaled rate retaining fraction theta of the variance."""
    if not 0 < theta < 1 or not isfinite(max_rho) or max_rho <= 0:
        raise ValueError("invalid fraction or rate cap")

    def cov(x):
        return moments(samples, epochs, x, reward)[2]

    var = cov(0.)
    if var <= 0:
        raise ValueError("a positive, numerically resolved variance is required")
    high = min(1., max_rho)
    while cov(high) > theta*var:
        if high >= max_rho:
            raise ArithmeticError("crossing outside bracket")
        high = min(2*high, max_rho)
    return brentq(lambda x: cov(x)-theta*var, 0., high)
