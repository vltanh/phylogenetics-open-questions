"""Independent finite-pattern and conditional tail checks, with Decimal arithmetic."""

from decimal import Decimal as D, getcontext
from itertools import product

getcontext().prec = 96

LETTERS = range(4)
PATTERNS = tuple(product(LETTERS, repeat=3))
QUARTER = D(1) / 4
LAMBDA = D(4) / 3
LENGTHS = (D(".2"), D(".5"), D(".7"))
PI = (D(".1"), D(".3"), D(".2"), D(".4"))


def hellinger(p, q):
    return sum((x.sqrt() - y.sqrt()) ** 2 for x, y in zip(p, q)).sqrt()


def close(value, target, relative=D("1e-45")):
    assert abs(value - target) <= relative * max(abs(target), D("1e-55")), (
        value, target, relative
    )


def jc_star(lengths, shape=None, cut=None):
    factors = {}
    for subset in product((0, 1), repeat=3):
        path = LAMBDA * sum((t for t, use in zip(lengths, subset) if use), D(0))
        if cut is not None and subset[cut]:
            factors[subset] = D(0)
        elif shape is None:
            factors[subset] = (-path).exp()
        else:
            factors[subset] = (1 + path / shape) ** (-shape)

    def pattern_prob(pattern):
        total = D(0)
        for ancestor in LETTERS:
            for subset, mixture in factors.items():
                coefficient = QUARTER
                for j, use in enumerate(subset):
                    coefficient *= D(ancestor == pattern[j]) - QUARTER if use else QUARTER
                total += coefficient * mixture
        return total

    return tuple(pattern_prob(pattern) for pattern in PATTERNS)


def identity():
    return tuple(tuple(D(i == j) for j in LETTERS) for i in LETTERS)


def multiply(left, right):
    return tuple(tuple(sum(left[i][k] * right[k][j] for k in LETTERS)
                       for j in LETTERS) for i in LETTERS)


def transitions(q, length):
    """Uniformization keeps cross-class entries nonnegative even at u=0."""
    rate = max(-q[i][i] for i in LETTERS)
    unit = identity()
    embedded = tuple(tuple(unit[i][j] + q[i][j] / rate for j in LETTERS)
                     for i in LETTERS)
    power = identity()
    mass = (-rate * length).exp()
    result = [[mass * power[i][j] for j in LETTERS] for i in LETTERS]
    for n in range(1, 100):
        mass *= rate * length / n
        power = multiply(power, embedded)
        for i in LETTERS:
            for j in LETTERS:
                result[i][j] += mass * power[i][j]
        if mass < D("1e-70"):
            break
    else:
        raise AssertionError("Uniformization sum needs more terms")
    return result


def normalized_generator(pi, exchange):
    q = [[exchange(i, j) * pi[j] if i != j else D(0) for j in LETTERS]
         for i in LETTERS]
    for i, row in enumerate(q):
        row[i] = -sum(row)
    rate = -sum(pi[i] * q[i][i] for i in LETTERS)
    return tuple(tuple(x / rate for x in row) for row in q)


def star(q, pi, lengths=LENGTHS):
    a, b, c = (transitions(q, t) for t in lengths)
    return tuple(sum(pi[h] * a[h][i] * b[h][j] * c[h][k] for h in LETTERS)
                 for i, j, k in PATTERNS)


def rate_fixture(pi, classes, varied_pair, other_rate, first_order):
    def q(u):
        return normalized_generator(
            pi, lambda i, j: D(1) if varied_pair(i, j) else u * other_rate(i, j)
        )

    stationary_limit = star(q(D(0)), pi)
    distances = []
    for u in (D("1e-7"), D("1e-8")):
        law = star(q(u), pi)
        close(sum(law), D(1))
        leakage = sum(p for pattern, p in zip(PATTERNS, law)
                      if len({classes[i] for i in pattern}) > 1)
        close(leakage / u, first_order, D("6e-5"))
        close(hellinger(law, stationary_limit) ** 2 / u, first_order, D("6e-5"))
        distances.append(hellinger(law, stationary_limit))
    close(distances[0] / distances[1], D(10).sqrt(), D("6e-5"))
    assert all(p == 0 for pattern, p in zip(PATTERNS, stationary_limit)
               if len({classes[i] for i in pattern}) > 1)


def gamma_fixtures():
    for shape in (D(".35"), D(1), D("2.4")):
        q = jc_star(LENGTHS, shape, cut=0)
        d = []
        for t in (D("1e13"), D("1e14")):
            p = jc_star((t,) + LENGTHS[1:], shape)
            close(sum(p), D(1))
            # Pair moment for the two first leaves, after summing the third.
            identity_prob = sum(x for pattern, x in zip(PATTERNS, p)
                                if pattern[0] == pattern[1])
            close((4 * identity_prob - 1) / 3,
                  (1 + LAMBDA * (t + LENGTHS[1]) / shape) ** (-shape))
            d.append(hellinger(p, q))
        close(d[0] / d[1], D(10) ** shape, D("7e-5"))
    q = jc_star(LENGTHS)
    distances = [hellinger(jc_star(LENGTHS, s), q) for s in (D("1e5"), D("1e6"))]
    close(distances[0] / distances[1], D(10), D("7e-5"))
    q = jc_star(LENGTHS, cut=0)
    lengths = [(t,) + LENGTHS[1:] for t in (D(30), D(33))]
    d = [hellinger(jc_star(ell), q) for ell in lengths]
    close(d[0] / d[1], (3 * LAMBDA).exp(), D("1e-15"))


def affinity_and_tail_mass():
    p = (D(".23"), D(".71"), D(".06"))
    q = (D(".25"), D(".75"), D(0))
    for n in range(1, 6):
        affinity = D(0)
        for x in product(range(3), repeat=n):
            term = D(1)
            for i in x:
                term *= p[i] * q[i]
            affinity += term.sqrt()
        close(affinity, (1 - hellinger(p, q) ** 2 / 2) ** n)
    d0 = D(".8")
    w = D(".15")
    for b, n in product((D(".3"), D(1), D(3)), (100, 400, 1600)):
        target = D(".5") / D(n).sqrt()
        theta = -target.ln()
        survival = w * ((-theta).exp() / d0) ** b
        close(survival, w * (D(".5") / (d0 * D(n).sqrt())) ** b)


if __name__ == "__main__":
    affinity_and_tail_mass()
    gamma_fixtures()
    same_class = lambda i, j: i % 2 == j % 2
    rate_fixture((QUARTER,) * 4, (0, 1, 0, 1), same_class,
                 lambda i, j: D(1), 2 * sum(LENGTHS))
    selected = lambda i, j: {i, j} == {0, 2}
    other_rate = lambda i, j: D(i + j + 1) / 3
    normalized_flux = (
        sum(PI[i] * PI[j] * other_rate(i, j) for i in LETTERS for j in LETTERS
            if i != j and not selected(i, j))
        / (2 * PI[0] * PI[2])
    )
    rate_fixture(PI, (0, 1, 0, 2), selected, other_rate,
                 normalized_flux * sum(LENGTHS))
    print("Enumerated 64 patterns per star for all five saturation regimes.")
    print("Checked leakage constants, product affinities and calibrated tail masses.")
