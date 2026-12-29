"""Exact checks for the rational score derivatives and polynomial identities."""

from itertools import permutations, product

from sympy import Matrix, Rational, cancel, diff, expand, factor, symbols


def claw_probabilities(x, y, z):
    s = x * y + x * z + y * z
    w = x * y * z
    offset = 1 - s - 2 * w
    return [
        1 + 3 * s + 6 * w,
        offset + 4 * x * y,
        offset + 4 * x * z,
        offset + 4 * y * z,
        1 - s + 2 * w,
    ]


def class_index(states):
    a, b, c = states
    if a == b == c:
        return 0
    if a == b:
        return 1
    if a == c:
        return 2
    if b == c:
        return 3
    return 4


def verify_pattern_formula(x, y, z, probs):
    def transition(edge, root, tip):
        return edge * int(root == tip) + (1 - edge) / 4

    for tips in product(range(4), repeat=3):
        direct = sum(
            transition(x, root, tips[0])
            * transition(y, root, tips[1])
            * transition(z, root, tips[2]) / 4
            for root in range(4)
        )
        assert expand(64 * direct - probs[class_index(tips)]) == 0


def derivatives(probs, axes):
    jac = Matrix([[diff(f, t) for t in axes] for f in probs])
    hess = [Matrix([[diff(f, t, u) for t in axes] for u in axes]) for f in probs]
    return jac, hess


def gradient(probs, jac, counts, point):
    return [
        cancel(sum(count * jac[i, j] / probs[i] for i, count in enumerate(counts)).subs(point))
        for j in range(3)
    ]


def log_hessian(probs, jac, hess, weights, point):
    result = Matrix.zeros(3)
    for i, weight in enumerate(weights):
        row = jac[i, :].subs(point)
        result += weight * (hess[i].subs(point) - row.T * row / probs[i].subs(point))
    return result


def verify_boundary_and_saddles(probs, jac, hess, axes):
    for point in set(permutations((Rational(1, 8), Rational(1, 8), 1))):
        subs = dict(zip(axes, point))
        assert all(p.subs(subs) > 0 for p in probs)
        score = gradient(probs, jac, (1, 10, 10, 10, 1), subs)
        assert score[point.index(1)] == Rational(732, 5929)
        assert all(score[j] == 0 for j, t in enumerate(point) if t != 1)
    for point in set(permutations((Rational(1, 10), Rational(1, 10), Rational(1, 2)))):
        subs = dict(zip(axes, point))
        counts = [34, 207, 207, 207, 180]
        assert gradient(probs, jac, counts, subs) == [0, 0, 0]
        weights = [c / p.subs(subs) for c, p in zip(counts, probs)]
        H = log_hessian(probs, jac, hess, weights, subs)
        unique = point.index(Rational(1, 2))
        basis = Matrix([[int(j != unique) for j in range(3)],
                        [int(j == unique) for j in range(3)]])
        assert (basis * H * basis.T).det() < 0


def verify_symbolic_hessian(probs, jac, hess, axes):
    x, y, z = axes
    point = {y: x}
    A, B1, B2, _, D = [p.subs(point) for p in probs]
    c = 1 - x*x - 2*x*z - 2*x*x*z
    weights = [
        (c + 4*x*z + 8*x*x - 8*x)/(3*B1*B2),
        1/B1, 1/B2, 1/B2, 2*(c-4*x)/(B1*B2),
    ]
    H = log_hessian(probs, jac, hess, weights, point)
    basis = Matrix([[1, 1, 0], [0, 0, 1]])
    G = (basis * H * basis.T).applyfunc(factor)
    polynomial = (
        1-x-6*x**2-26*x**3+21*x**4+11*x**5+x*z+19*x**2*z-12*x**2*z**2
        -10*x**3*z-16*x**3*z**2+12*x**3*z**3+26*x**4*z+20*x**4*z**3
        +25*x**5*z+16*x**5*z**2+20*x**5*z**3+3*x**6*z+12*x**6*z**2+12*x**6*z**3
    )
    denominator = (x-1)*(2*x*z-x-1)*(2*x*z+x+1)**3*(2*x*x*z-3*x*x+2*x*z-1)**3*A
    assert cancel(G.det() * denominator + 1024*x**3*(x-z)*polynomial) == 0
    cap = Rational(11, 50)
    assert 4*cap+3*cap**2 > 1
    assert 7-26*cap > 0
    assert 1-cap-6*cap**2-26*cap**3 > 0


def verify_diagonal(t):
    fa = (1-t)*(1+2*t)*(1+t)/(1+9*t**2+6*t**3)
    fb = (1+2*t)*(1-3*t)/(1+t+2*t**2)
    assert cancel(diff(fa, t)*(1+9*t**2+6*t**3)**2 +
                  2*(6*t**4+12*t**3+21*t**2+10*t-1)) == 0
    assert cancel(diff(fb, t)*(1+t+2*t**2)**2+2*(2*t**2+8*t+1)) == 0
    polynomial = (1+6*t+39*t**2-80*t**3-447*t**4-654*t**5-429*t**6
                  -144*t**7+72*t**8+36*t**9)
    ratio = cancel(diff(fa, t)/(-diff(fb, t)))
    denom = (2*t**2+8*t+1)**2*(6*t**3+9*t**2+1)**3
    assert cancel(denom*diff(ratio, t) + 16*(2*t**2+t+1)*polynomial) == 0
    cap = Rational(1, 10)
    assert 1 - (80*cap**3 + 447*cap**4 + 654*cap**5 + 429*cap**6 + 144*cap**7) > 0


def main():
    x, y, z = symbols("x y z")
    probs = claw_probabilities(x, y, z)
    verify_pattern_formula(x, y, z, probs)
    jac, hess = derivatives(probs, (x, y, z))
    verify_boundary_and_saddles(probs, jac, hess, (x, y, z))
    verify_symbolic_hessian(probs, jac, hess, (x, y, z))
    verify_diagonal(x)
    print("Verified 64 symbolic pattern formulas, three boundary derivatives, "
          "three exact saddles, and the Hessian and diagonal polynomial identities.")


if __name__ == "__main__":
    main()
