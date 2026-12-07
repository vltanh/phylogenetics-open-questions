"""Certify the binary complexity counterexample using rational arithmetic."""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from math import comb, prod

K = 4
LAMBDA = F(99, 200)
MAGNETIZATIONS = (F(9, 10), -F(9, 100))
TRIAL = (F(1, 11), F(10, 11))
UNIFORM = (F(1, 2), F(1, 2))
CHANNEL = ((F(299, 400), F(101, 400)), (F(101, 400), F(299, 400)))


def posterior(m):
    return ((1 + m) / 2, (1 - m) / 2)


def log_interval(w, terms=16):
    """Bounds from the absolutely convergent atanh expansion of log(w)."""
    assert w > 0
    z = (w - 1) / (w + 1)
    center = 2 * sum((z ** (2 * j + 1) / (2 * j + 1) for j in range(terms)), F(0))
    error = 2 * abs(z) ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return center - error, center + error


def shannon_interval(rows):
    lower = upper = F(0)
    for probability, w in rows:
        lo, hi = log_interval(w)
        lower += probability * w * lo
        upper += probability * w * hi
    return lower, upper


def raw_edge(a, b):
    return sum(a[i] * b[j] * CHANNEL[i][j] for i, j in product(range(2), repeat=2))


def raw_vertex(messages):
    return sum(prod(sum(p[j] * CHANNEL[i][j] for j in range(2)) for p in messages)
               for i in range(2))


def verify():
    messages = tuple(map(posterior, MAGNETIZATIONS))
    assert sum(TRIAL) == 1
    assert all(p > 0 for message in messages for p in message)
    assert all(sum(weight * message[i] for weight, message in zip(TRIAL, messages)) == F(1, 2)
               for i in range(2))
    assert CHANNEL[0][1] == CHANNEL[1][0] == (1 - LAMBDA) / 2
    assert sum(CHANNEL[0]) == sum(CHANNEL[1]) == 1
    assert K * LAMBDA ** 2 == F(9801, 10000) < 1

    edge = []
    for i, j in product(range(2), repeat=2):
        w = raw_edge(messages[i], messages[j]) / raw_edge(UNIFORM, UNIFORM)
        assert w == 1 + LAMBDA * MAGNETIZATIONS[i] * MAGNETIZATIONS[j]
        edge.append((TRIAL[i] * TRIAL[j], w))

    vertex = []
    reference_vertex = raw_vertex((UNIFORM,) * (K + 1))
    for j in range(K + 2):
        w = raw_vertex((messages[0],) * j + (messages[1],) * (K + 1 - j)) / reference_vertex
        a, b = MAGNETIZATIONS
        direct = ((1 + LAMBDA * a) ** j * (1 + LAMBDA * b) ** (K + 1 - j)
                  + (1 - LAMBDA * a) ** j * (1 - LAMBDA * b) ** (K + 1 - j)) / 2
        assert w == direct
        vertex.append((comb(K + 1, j) * TRIAL[0] ** j * TRIAL[1] ** (K + 1 - j), w))

    assert sum(p * w for p, w in edge) == sum(p * w for p, w in vertex) == 1
    edge_lo, edge_hi = shannon_interval(edge)
    vertex_lo, vertex_hi = shannon_interval(vertex)
    lower = F(K + 1, 2) * edge_lo - vertex_hi
    upper = F(K + 1, 2) * edge_hi - vertex_lo
    assert -F(8, 10**6) < lower <= upper < -F(7, 10**6)

    # Check the claimed sixth-order coefficient at the critical lambda.
    d = K + 1
    mu2, mu3 = F(10), F(90)
    critical = F(1, 2)
    sixth = (F(d, 12) * (K * critical ** 6 - critical ** 3) * mu3 ** 2
             + comb(d, 3) * critical ** 6 * mu2 ** 3)
    assert sixth == -F(875, 16)
    with localcontext() as context:
        context.prec = 18
        print("Certified complexity enclosure:",
              Decimal(lower.numerator) / Decimal(lower.denominator),
              Decimal(upper.numerator) / Decimal(upper.denominator))
    print("Verified the original vertex and edge normalizations, uniform barycentre, and strict subcriticality.")


if __name__ == "__main__":
    verify()
