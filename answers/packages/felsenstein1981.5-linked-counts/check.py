"""Analytic, finite-state and quadrature checks for paired branch lengths."""

from math import exp, expm1, log, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.linalg import expm
from scipy.optimize import brentq

from branches import branch, crossing, moments


def close(a, b):
    np.testing.assert_allclose(a, b, atol=3e-12, rtol=3e-10)


def root(rate=1.):
    return [(None, {"p": rate}, {})]


def sisters(t, x):
    a = (2 + x*exp(-(1+x/2)*t))/(2+x)
    m = np.linalg.solve([[6, -4, 0], [-x/2, 3+x/2, -1], [0, -x, 1+x]], [2., 2., 2.])
    d = x*x+13*x+18
    close(m-1, np.array([4, 6, x+18])/d)
    return np.dot([(1-a)**2, 2*a*(1-a), a*a], m-1)


def examples():
    for t in (0., .25, 2., 5.):
        tree = [(t, dict(a=1., b=1.), dict(a="p", b="p"))] + root()
        for x in (0., .25, 2., 15.):
            close(moments("ab", tree, x, branch(1)), (1+t, 1+t, sisters(t, x)))
    close(sisters(0., 2.), 5/12)
    close(sisters(100., 2.), 3/16)
    for k in (.4, 1., 2.5):
        close(crossing("pp", root(k), branch(2)), k*(sqrt(193)-11)/2)


def kernel(x, d):
    # Kill the process at the first marginal coalescence.
    q = np.array([[-6, 4, 0], [x/2, -3-x/2, 1], [0, x, -1-x]])

    def integrand(t):
        return expm(q*t)[2, 2]*expm1(t-d)**2

    return quad(integrand, 0., d, epsabs=1e-15)[0]


def short():
    for d in (.2, .1, .05):
        tree = [(d, dict(p=1.), dict(p="p"))] + root()
        v = 1-2*d*exp(-d)-exp(-2*d)
        close(kernel(0, d), v)
        x = crossing("pp", tree, branch(1, 0))
        close(kernel(x, d), v/2)
        for y in (0., 2., x):
            u, _, c = moments("pp", tree, y, branch(1, 0))
            close(u, -expm1(-d))
            close(c, kernel(y, d))
            assert c >= exp(-y*d)*v-1e-13
        assert x >= log(2)/d
        print(f"segment {d:.2f}, half loss at {x:.8f}")
    limit = brentq(lambda a: quad(lambda t: 3*exp(-a*t)*(1-t)**2, 0., 1.)[0]-.5, 0., 8.)
    assert abs(kernel(limit/1e-5, 1e-5)/kernel(0., 1e-5)-.5) < 1e-5
    print(f"scaled limit {limit:.8f}")


def discord():
    tree = [(.2, dict(a=1, b=1, c=1), dict(a="d", b="d", c="c")),
            (.5, dict(d=1, c=1), dict(d="p", c="p"))] + root()
    # The discordant clade a,c can arise only from a root triple.
    q = exp(-.5)/3
    ac, bc = branch(5), branch(6)
    close(moments("abc", tree, 0., ac), (q, q, 2*q-q*q))
    close(moments("abc", tree, 0., ac, bc), (q, q, -q*q))
    print(f"discordant half loss at {crossing('abc', tree, ac):.8f}")
    for model in (tree, [(.2, dict(a=.5, b=2, c=1.1), dict(a="d", b="d", c="c")),
                         (.5, dict(d=1.5, c=.6), dict(d="p", c="p"))]+root(.7)):
        fs = [ac, bc, branch(1)]
        cov = []
        for x in range(6):
            mat = np.array([[moments("abc", model, x, a, b)[2] for b in fs] for a in fs])
            close(mat, mat.T)
            cov.append(mat)
            def signed(i, state):
                return ac(i, state)-2*bc(i, state)+.5*branch(1)(i, state)
            z = np.array([1, -2, .5])
            close(z @ mat @ z, moments("abc", model, x, signed)[2])
        for i in range(1, len(cov)-1):
            assert cov[i][0, 0]**2 <= cov[i-1][0, 0]*cov[i+1][0, 0]+1e-12
        for k in range(len(cov)):
            assert np.linalg.eigvalsh((-1)**k*np.diff(cov, n=k, axis=0)).min() > -1e-10


if __name__ == "__main__":
    examples()
    short()
    discord()
