"""Exact finite checks for the BSC update and complexity derivatives."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from functools import cache


@cache
def factorize(n):
    powers = defaultdict(int)
    divisor = 2
    while divisor * divisor <= n:
        while n % divisor == 0:
            powers[divisor] += 1
            n //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if n > 1:
        powers[n] += 1
    return dict(powers)


def log_expression(terms):
    coefficients = defaultdict(F)
    for weight, argument in terms:
        if weight:
            assert argument > 0
            for p, e in factorize(argument.numerator).items():
                coefficients[p] += weight * e
            for p, e in factorize(argument.denominator).items():
                coefficients[p] -= weight * e
    return {p: c for p, c in coefficients.items() if c}


def star_terms(theta, observations):
    return tuple(prod(1 + sign * theta * x for x in observations) for sign in (1, -1))


def star_weight(theta, observations):
    return sum(star_terms(theta, observations)) / 2


def tree_update(k, theta, law):
    out = defaultdict(F)
    for observations in product(law, repeat=k):
        plus, minus = star_terms(theta, observations)
        if plus + minus:
            m = (plus - minus) / (plus + minus)
            out[m] += (plus + minus) * prod(law[x] for x in observations) / 2
    assert sum(out.values()) == 1
    assert all(out[m] == out[-m] for m in out)
    return out


def direct_directional(k, theta, law, signed):
    d = k + 1
    for (a, p), (b, q) in product(law.items(), signed.items()):
        r = 1 + theta * a * b
        yield d * p * q * r, r
    for prefix in product(law, repeat=k):
        p = prod(law[x] for x in prefix)
        for b, q in signed.items():
            r = star_weight(theta, prefix + (b,))
            yield -d * p * q * r, r


def collapsed_directional(k, theta, law, updated, signed):
    for a, b in product(law.keys() | updated.keys(), signed):
        r = 1 + theta * a * b
        first = law.get(a, F(0)) - updated.get(a, F(0))
        yield (k + 1) * first * signed[b] * r, r


def direct_channel_derivative(k, theta, law):
    d = k + 1
    for (a, p), (b, q) in product(law.items(), repeat=2):
        yield F(d, 2) * p * q * a * b, 1 + theta * a * b
    for m in product(law, repeat=d):
        derivative = sum(
            sign * m[i] * prod(1 + sign * theta * m[j] for j in range(d) if j != i)
            for i in range(d) for sign in (1, -1)
        ) / 2
        yield -prod(law[x] for x in m) * derivative, star_weight(theta, m)


def collapsed_channel_derivative(k, theta, law, updated):
    d = k + 1
    for (a, p), (b, q) in product(law.items(), repeat=2):
        yield F(d, 2) * p * q * a * b, 1 + theta * a * b
    for (a, p), (b, q) in product(updated.items(), law.items()):
        yield -d * p * q * a * b, 1 + theta * a * b


def check_combination(a, b):
    joint_second = sum(
        (s * a + t * b) ** 2 / (1 + s * t * a * b)
        for s, t in product((1, -1), repeat=2)
    ) / 4
    factor = (2 - a*a - b*b) / (1 - a*a*b*b)
    assert 1 <= factor <= 2
    assert joint_second == a*a + b*b - a*a*b*b * factor


def main():
    law = {F(-2, 3): F(1, 4), F(0): F(1, 2), F(2, 3): F(1, 4)}
    for k in (2, 3, 4):
        for theta in (F(1, 2), F(4, 5)):
            updated = tree_update(k, theta, law)
            signed = {x: updated.get(x, 0) - law.get(x, 0) for x in updated.keys() | law.keys()}
            assert any(signed.values())
            assert log_expression(direct_directional(k, theta, law, signed)) == log_expression(
                collapsed_directional(k, theta, law, updated, signed)
            )
            assert log_expression(direct_channel_derivative(k, theta, law)) == log_expression(
                collapsed_channel_derivative(k, theta, law, updated)
            )
            assert any(sum(p * x**j for x, p in signed.items()) for j in (2, 4, 6))
    for a, b in product((F(0), F(1, 12), F(3, 4), F(1)), (F(0), F(1, 7), F(8, 9))):
        check_combination(a, b)
    for k in range(2, 12):
        moment_coefficient = F(k, k - 1)
        derivative_coefficient = -F(k + 1, 4*k) * moment_coefficient**2
        assert derivative_coefficient / 3 == -F(k*(k+1), 12*(k-1)**2)
    print("Checked the two exact first-variation formulas for six BSC trial experiments")
    print("Checked the two-signal moment formula and cubic coefficient algebra")


if __name__ == "__main__":
    main()
