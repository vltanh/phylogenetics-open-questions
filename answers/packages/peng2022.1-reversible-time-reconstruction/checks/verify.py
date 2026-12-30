"""Independent pruning and waiting-time checks for exact population data."""
from itertools import combinations
from pathlib import Path
import sys

import numpy as np
from numpy.polynomial.legendre import leggauss
from numpy.polynomial.laguerre import laggauss
from scipy.linalg import expm
from numpy.testing import assert_allclose

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from algorithm.reconstruct import reconstruct_f81, reconstruct_reversible


def near(x, y):
    assert_allclose(x, y, rtol=3e-8, atol=2e-10)


def waiting():
    for theta in (.2, .6, 3.1):
        c = 2 / theta
        # Order the states by the number of surviving ingroup lineages.
        rates = c * np.array([[0., 0, 0], [1, -1, 0], [0, 3, -3]])
        for b in (0., .012, 1.):
            for s in (0., .001, .73, 4.):
                z, u = np.exp(-c * np.array([b, s]))
                delta = u + z * u * (1 - u*u) / 2
                initial = np.array([0, 1-z, z])
                near(delta, (initial @ expm(s * rates))[1:].sum())
                assert u <= delta <= 1.5 * u + 1e-15
                assert s == 0 or 0 < delta < 1


def spectral():
    pi = np.array([.1, .2, .3, .4])
    exchange = np.array([[0, 1, 2, 3], [1, 0, 4, 2], [2, 4, 0, 1], [3, 2, 1, 0]])
    for rates in [exchange, np.array([[0, 3, 1, 1], [3, 0, 1, 1],
                                      [1, 1, 0, 3], [1, 1, 3, 0]])]:
        q = rates * pi
        q -= np.diag(q.sum(axis=1))
        q /= -pi @ np.diag(q)
        for theta in [.2, .7]:
            ages = [0., .87, .12, .87]
            pairs = []
            for t in ages:
                pair = np.zeros_like(q)
                for x, w in zip(*laggauss(52)):
                    kernel = expm((t + theta*x/2) * q)
                    pair += w * kernel.T @ np.diag(pi) @ kernel
                pairs.append(pair)
            fit = reconstruct_reversible(pairs)
            near(fit.Q, q)
            near(fit.pi, pi)
            near(fit.ages, ages)
            near(fit.theta, theta)
            try:
                reconstruct_reversible([pairs[1]] * 2)
            except ValueError:
                pass
            else:
                raise AssertionError("identical pair ages accepted")


def prune(pi, t, T, theta):
    k = len(pi)
    q = (np.tile(pi, (k, 1)) - np.eye(k)) / (1 - pi @ pi)
    c = 2 / theta
    p = np.zeros((k, k, k))
    nodes, weights = laggauss(36)
    def add(prob, age, pair):
        i, j = pair
        other = 3 - i - j
        a = expm(q * age)
        # Reversibility contracts the root path between the cherry and its sister.
        tensor = np.zeros_like(p)
        for x, w in zip(nodes, weights):
            b = expm(q * (age + 2*x/c))
            tensor += w * np.einsum("s,si,sj,sk->ijk", pi, a, a, b)
        p[:] += prob * tensor.transpose(np.argsort([i, j, other]))
    # Inside the internal branch the remaining line cannot meet the third tip until T.
    for x, w in zip(*leggauss(24)):
        age = t + (x + 1) * (T - t) / 2
        prob = c * np.exp(-c * (age-t)) * w * (T-t) / 2
        a = expm(q * age)
        for y, v in zip(nodes, weights):
            b = expm(q * (2*(T+y/c) - age))
            p += prob * v * np.einsum("s,si,sj,sk->ijk", pi, a, a, b)
    # Above the internal branch the first pair is uniform among the surviving pairs.
    for x, w in zip(nodes, weights):
        for pair in combinations(range(3), 2):
            add(np.exp(-c * (T-t))*w/3, T + x/(3*c), pair)
    return q, p


def triples():
    for pi in map(np.array, [[.25]*4, [.1, .2, .3, .4], [.2, .8], [.5, .5]]):
        for t, T in [(0., .45), (.32, .32), (.21, .74)]:
            theta = .36
            q, p = prune(pi, t, T, theta)
            a, b = p.sum(axis=2), p.sum(axis=1)
            near(p.sum(), 1)
            near(p.sum(axis=0), b)
            if min(pi) == .5:
                try:
                    reconstruct_f81(a, b, p)
                except ValueError:
                    continue
                raise AssertionError("symmetric binary contrast accepted")
            fit = reconstruct_f81(a, b, p)
            near(fit.theta, theta)
            near(fit.ages, [t, T])
            near(fit.Q, q)
            near(fit.pi, pi)


if __name__ == "__main__":
    waiting()
    spectral()
    triples()
    print("Waiting chains, pair quadrature and triple pruning agree with the inverses.")
