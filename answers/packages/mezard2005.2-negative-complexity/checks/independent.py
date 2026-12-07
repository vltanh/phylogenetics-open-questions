"""Independent exact checks of the skew expansion and binary score witnesses."""

from fractions import Fraction as Q
from itertools import product
from math import comb, prod

from verify import CHANNEL, K, LAMBDA, MAGNETIZATIONS, TRIAL


def log_bounds(x):
    """Use the alternating series after reduction to [1, 3/2]."""
    if x < 1:
        lower, upper = log_bounds(1/x)
        return -upper, -lower

    def interval(value, terms=36):
        u = value-1
        lo = sum((-1)**(i+1)*u**i/i for i in range(1, terms+1))
        return lo, lo+u**(terms+1)/(terms+1)

    power = 0
    while x > Q(3, 2):
        x *= Q(2, 3)
        power += 1
    lo, hi = interval(x)
    base_lo, base_hi = interval(Q(3, 2))
    return lo+power*base_lo, hi+power*base_hi


def witness():
    trial = tuple(zip(TRIAL, MAGNETIZATIONS))
    posterior = tuple((p, ((1+m)/2, (1-m)/2)) for p, m in trial)
    edge = {}
    vertex = {}
    for (p, m), (q, n) in product(posterior, repeat=2):
        weight = 2*sum(m[x]*CHANNEL[x][y]*n[y] for x, y in product(range(2), repeat=2))
        edge[weight] = edge.get(weight, 0)+p*q
    for rows in product(posterior, repeat=K+1):
        weight = 2**K*sum(prod(sum(CHANNEL[x][y]*m[y] for y in range(2))
                              for _, m in rows) for x in range(2))
        vertex[weight] = vertex.get(weight, 0)+prod(p for p, _ in rows)

    def weighted_bounds(law):
        assert sum(law.values()) == sum(w*p for w, p in law.items()) == 1
        return tuple(sum(p*w*log_bounds(w)[i] for w, p in law.items()) for i in range(2))

    edge_lo, edge_hi = weighted_bounds(edge)
    vertex_lo, vertex_hi = weighted_bounds(vertex)
    lower, upper = Q(K+1, 2)*edge_lo-vertex_hi, Q(K+1, 2)*edge_hi-vertex_lo
    assert -Q(8, 10**6) < lower <= upper < -Q(7, 10**6)
    assert 0 < K*LAMBDA**2 < 1


def multiply(left, right):
    result = [Q(0)]*7
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            if i+j < len(result):
                result[i+j] += a*b
    return result


def entropy_coefficients(u):
    u = list(u) + [Q(0)]*(7-len(u))
    square = multiply(u, u)
    cube = multiply(square, u)
    return [a+b/2-c/6 for a, b, c in zip(u, square, cube)]


def star_coefficients(sample, lam):
    plus = minus = [Q(1)]
    for m in sample:
        plus = multiply(plus, [Q(1), lam*m])
        minus = multiply(minus, [Q(1), -lam*m])
    delta = [(a+b)/2 for a, b in zip(plus, minus)]
    delta[0] -= 1
    return entropy_coefficients(delta)


def exact_expansion(k, lam, law):
    edge = [Q(0)]*7
    star = [Q(0)]*7
    for (p, m), (q, n) in product(law, repeat=2):
        for j, value in enumerate(entropy_coefficients([Q(0), Q(0), lam*m*n])):
            edge[j] += p*q*value
    for rows in product(law, repeat=k+1):
        probability = prod(p for p, _ in rows)
        for j, value in enumerate(star_coefficients([m for _, m in rows], lam)):
            star[j] += probability*value
    return [Q(k+1, 2)*a-b for a, b in zip(edge, star)]


def verify_skew_expansion():
    for k, lam, r in ((2, Q(1, 3), 3), (3, Q(4, 9), 5), (4, Q(1, 2), 10), (6, Q(1, 4), 7)):
        law = ((Q(1, r+1), Q(r)), (Q(r, r+1), Q(-1)))
        mu2 = sum(w*x*x for w, x in law)
        mu3 = sum(w*x**3 for w, x in law)
        coefficients = exact_expansion(k, lam, law)
        expected = [Q(0)]*7
        expected[4] = Q(k+1, 4)*lam**2*(1-k*lam**2)*mu2**2
        expected[6] = Q(k+1, 12)*(k*lam**6-lam**3)*mu3**2 + comb(k+1, 3)*lam**6*mu2**3
        assert coefficients == expected
        if k*lam**2 == 1:
            assert coefficients[6] < 0
    invariant = ((Q(1, 6), Q(1)), (Q(1, 6), Q(-1)), (Q(2, 3), Q(0)))
    assert exact_expansion(4, Q(1, 2), invariant) == exact_expansion(4, Q(-1, 2), invariant)


if __name__ == "__main__":
    witness()
    verify_skew_expansion()
    print("Independent rational checks agree with the explicit sign and skew expansion")
