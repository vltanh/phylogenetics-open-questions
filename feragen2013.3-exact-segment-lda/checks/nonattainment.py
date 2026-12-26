#!/usr/bin/env python3
"""Exact fixtures for the finite, unattained open-book Fisher supremum.

These checks independently construct the labelled samples and the escaping
segments. They verify algebra and projection certificates, not the geometric
proof that *every* finite segment fails to attain the bound.
"""
from fractions import Fraction as F
import json
import random


def sample(d):
    assert d >= 1
    out = []
    for r in range(1, 6):
        for page in (1, 2):
            for h in range(d):
                for sign in (-1, 1):
                    spine = [F(2) for _ in range(d)]
                    spine[h] += sign
                    out.append((tuple(spine), page, F(r), r, 6-r))
    return out


def moments(data, values):
    ma = sum(p[3] for p in data)
    mb = sum(p[4] for p in data)
    a = sum(p[3]*f for p, f in zip(data, values))/ma
    b = sum(p[4]*f for p, f in zip(data, values))/mb
    da = sum(p[3]*(f-a)**2 for p, f in zip(data, values))
    db = sum(p[4]*(f-b)**2 for p, f in zip(data, values))
    return a, b, da+db, (a-b)**2/(da+db) if da+db else None


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def verify_universal(data, values, d):
    mean = sum(values)/len(values)
    centered = [f-mean for f in values]
    s = [p[2]-3 for p in data]
    cov = dot(s, centered)
    q = dot(centered, centered)
    assert dot(s, s) == 40*d and sum(s) == 0
    residual = [g-cov/F(40*d)*r for g, r in zip(centered, s)]
    assert F(40*d)*dot(residual, residual) == F(40*d)*q-cov**2
    a, b, den, score = moments(data, values)
    pooled = 6*q
    assert a-b == cov/F(30*d)
    assert den == pooled-30*d*(a-b)**2
    if score is not None:
        assert score <= F(1, 105*d)
        affine_radius = all(x == 0 for x in residual)
        assert (score == F(1, 105*d)) == affine_radius


def verify_segment(data, d, epsilon):
    assert 0 < epsilon < 1
    base = [F(2) for _ in range(d)]
    base[0] += 10/epsilon
    p = tuple(base+[F(10)])
    direction = tuple([epsilon]+[F(0)]*(d-1)+[F(-1)])
    length_parameter = F(6)/(1+epsilon**2)
    q = tuple(x+length_parameter*u for x, u in zip(p, direction))
    assert all(x > 0 for x in p+q) and p[-1] > 4 and q[-1] > 4
    values = []
    for spine, page, radius, wa, wb in data:
        folded = spine+(-radius,)
        displacement = tuple(x-y for x, y in zip(folded, p))
        parameter = dot(displacement, direction)/dot(direction, direction)
        value = radius+epsilon*(spine[0]-2)
        assert parameter == value/(1+epsilon**2)
        assert 0 < parameter < length_parameter
        projection = tuple(x+parameter*u for x, u in zip(p, direction))
        residual = tuple(x-y for x, y in zip(folded, projection))
        assert dot(residual, direction) == 0
        # Stationarity and convexity of Euclidean squared distance certify the
        # projection on this whole page-0 segment, using the book folding rule.
        values.append(value)
    a, b, denominator, score = moments(data, values)
    assert a == F(11, 3) and b == F(7, 3)
    assert denominator == F(560*d, 3)+120*epsilon**2
    assert score == F(16)/(1680*d+1080*epsilon**2)
    assert score < F(1, 105*d)
    assert F(1, 105*d)-score == 1080*epsilon**2/(105*d*(1680*d+1080*epsilon**2))
    verify_universal(data, values, d)
    return score


def main():
    rng = random.Random(201303)
    result = []
    scalar_checks = segment_checks = point_certificates = 0
    for d in (1, 2, 4, 7):
        data = sample(d)
        assert len(data) == 20*d
        assert sum(p[3] for p in data) == sum(p[4] for p in data) == 60*d
        for slope, shift in ((F(1), F(0)), (F(-3, 2), F(7))):
            verify_universal(data, [shift+slope*p[2] for p in data], d)
            scalar_checks += 1
        for _ in range(12):
            values = [F(rng.randrange(-11, 12), rng.randrange(1, 8)) for _ in data]
            verify_universal(data, values, d)
            scalar_checks += 1
        scores = []
        for denominator in (2, 3, 5, 10, 100):
            scores.append(verify_segment(data, d, F(1, denominator)))
            segment_checks += 1
            point_certificates += len(data)
        assert all(a < b for a, b in zip(scores, scores[1:]))
        result.append({'dimension': d, 'support_locations': len(data),
                       'class_size': 60*d, 'supremum': str(F(1, 105*d)),
                       'approaching_scores': [str(s) for s in scores]})
    print(json.dumps({'scalar_checks': scalar_checks, 'segments': segment_checks,
                      'projection_certificates': point_certificates,
                      'fixtures': result}, indent=2))


if __name__ == '__main__':
    main()
