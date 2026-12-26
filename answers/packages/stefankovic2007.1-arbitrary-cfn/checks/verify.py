"""Independently enumerate CFN sites and evaluate the quantitative gap."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product
from random import Random

from projection import PREFERRED, STATES, collapsed_projection, pair_table, pure


def direct(split, pendant, internal):
    result = dict.fromkeys(STATES, Q(0))
    for root, internal_sign, *tip_noise in product((1, -1), repeat=6):
        weight = (1 + internal_sign * internal) / 4
        for error, f in zip(tip_noise, pendant):
            weight *= (1 + error * f) / 2
        x = [root * e * (internal_sign if i in split else 1) for i, e in enumerate(tip_noise)]
        key = (x[0] * x[3], x[1] * x[2], x[0] * x[1])
        result[key] += weight
    return result


def mixture(sources):
    return {key: sum(mass * row[key] for mass, row in sources) for key in STATES}


def dec(frac):
    return Decimal(frac.numerator) / Decimal(frac.denominator)


def likelihood(p, q):
    return sum(dec(p[key]) * dec(q[key]).ln() for key in p)


def check():
    rng = Random(200701)
    repeats = 0
    for i, j in product(range(1, 10), repeat=2):
        if i == j:
            continue
        a, b = Q(i, 10), Q(j, 10)
        f, g = (a, b, b, a), (b, a, a, b)
        u, v, w = (a * a + b * b) / 2, a * b, a * a * b * b
        p, qstar, internal, safe, kappa, omega = collapsed_projection(u, v, w)
        assert p == mixture([(Q(1, 2), direct({0, 1}, f, Q(1))),
                             (Q(1, 2), direct({0, 1}, g, Q(1)))])
        assert 0 < internal < 1 and 0 < safe < Q(1, 2)
        p_uv, q_uv = pair_table(p), pair_table(qstar)
        assert sum(qstar.values()) == 1
        assert all(p[key] * q_uv[key[:2]] == qstar[key] * p_uv[key[:2]] for key in p)
        assert all(q_uv[s, t] == (1 + s * u) * (1 + t * u) / 4
                   for s, t in q_uv)
        alpha = safe / 2
        for rival in ({0, 1}, {0, 2}):
            generated = mixture([
                (Q(1, 2), direct(rival, f, 1 - 2 * alpha)),
                (Q(1, 2), direct(rival, g, 1 - alpha))
            ])
            other_pendant = tuple(Q(rng.randrange(1, 20), 20) for _ in range(4))
            other_internal = Q(rng.randrange(1, 20), 20)
            q = pure(rival, other_pendant, other_internal)
            assert q == direct(rival, other_pendant, other_internal)
            table = pair_table(q)
            assert table[1, 1] * table[-1, -1] >= table[1, -1] * table[-1, 1]
            d = sum(abs(q[k] - qstar[k]) for k in q)
            assert d >= omega
            with localcontext() as ctx:
                ctx.prec = 55
                assert likelihood(p, qstar) - likelihood(p, q) > dec(kappa * d ** 2 / 2)
                assert likelihood(generated, qstar) > likelihood(generated, q)
            repeats += 1
    print("72 exact collapsed laws and conditional orientation identities")
    print(f"{repeats} exact pure-law and rival checks, with high-precision likelihood comparisons")


def check_multiclass():
    probs = [(Q(1, 5), Q(3, 10), Q(7, 10)), (Q(1, 5), Q(7, 10), Q(3, 10)),
             (Q(3, 5), Q(1, 2), Q(1, 2))]
    u = sum(z * a * a for z, a, _ in probs)
    v = sum(z * a * b for z, a, b in probs)
    w = sum(z * a * a * b * b for z, a, b in probs)
    p, qstar, internal, safe, _, _ = collapsed_projection(u, v, w)
    assert p == mixture([(z, direct(PREFERRED, (a, b, b, a), Q(1))) for z, a, b in probs])
    assert pair_table(qstar)[1, 1] == (1 + u) ** 2 / 4
    print("Exact three-class fixture; positive internal mutation certificate:", safe)


if __name__ == "__main__":
    check()
    check_multiclass()
