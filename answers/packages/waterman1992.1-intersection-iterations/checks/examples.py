"""Exact local scores, witness strings, and searches on the constructed envelopes."""
from fractions import Fraction as Q
from itertools import product
from math import lcm


def constants(rows, T):
    M = len(rows)
    R = M*T
    assert M >= 2 and T >= 1
    assert all(0 <= a < T and 0 <= s and 0 <= t < R for a, s, t in rows)
    assert any(not (s or t) for a, s, t in rows)
    B = M*(2*R+T)
    return R, B, 4*B, 16*M


def blocks(j, row, T, R):
    a, s, t = row
    left = 'A'*(R+a)
    right = 'B'*(j*T)+'C'*(R-j*T)
    return left+'X'*(s+t)+right, left+'Y'*s+right


def words(rows, T):
    R, B, S, h = constants(rows, T)
    pairs = [blocks(j, row, T, R) for j, row in enumerate(rows)]
    F = 2*h*B + max(len(x) for x, _ in pairs) + 1
    tail = ('Y'*F).join(y for _, y in pairs)
    G = 2*h*B + len(tail) + 1
    x = ('X'*G).join(x for x, _ in pairs) + 'Z'*S
    y = 'Z'+('Y'*h+'Z')*(S-1)+tail
    return x, y


def dp(x, y, mu, lam):
    scale = lcm(mu.denominator, lam.denominator)
    pair = int(scale*mu)
    gap = int(scale*lam)
    previous = [0]*(len(y)+1)
    best = 0
    for a in x:
        current = [0]
        for j, b in enumerate(y):
            current.append(max(0, previous[j]+(scale if a == b else -pair),
                               previous[j+1]-gap, current[-1]-gap))
        best = max(best, max(current))
        previous = current
    return Q(best, scale)


def value(row, R, mu, lam):
    a, s, t = row
    beta = min(mu, 2*lam)
    return 2*R + a - s*beta - t*min(lam, 1+beta)


def check_paths():
    prices = tuple(product((0, Q(1, 3), 1, 3), (0, Q(1, 4), 1, 2, 5)))
    for T in (2, 3):
        R = 2*T
        for a, s, t in product(range(T), range(3), range(R)):
            row = a, s, t
            (x, y), (u, v) = (blocks(j, row, T, R) for j in range(2))
            assert dp(x, v, 0, 0) < 2*R and dp(u, y, 0, 0) < 2*R
            for mu, lam in prices:
                expected = max(2*R, value(row, R, mu, lam))
                assert max(2*R, dp(x, y, mu, lam)) == expected
                assert max(2*R, dp(u, v, mu, lam)) == expected
    T = 1
    rows = [(0, 0, 0), (0, 1, 1)]
    R, _, S, h = constants(rows, T)
    x, y = words(rows, T)
    for mu, lam in [(0, 0), (1, Q(1, 2*h)), (0, Q(1, h)), (1, 1)]:
        expected = max(S-h*(S-1)*lam, *(value(r, R, mu, lam) for r in rows))
        assert dp(x, y, mu, lam) == expected


def strip_rows(K):
    return [(3*K*K-2*K*j-j*j+e*(K+j), 2*K*e, 4*K*(K-j))
            for j, e in product(range(K+1), range(2))]


def fan_rows(K):
    return [(j+j*j, j, j*j) for j in range(K+1)]


def vertices(K):
    T = 10*K*K
    rows = strip_rows(K)
    R, _, S, width = constants(rows, T)
    for i in range(1, K//2+1):
        mu = Q(K+i, 2*K)
        ref = rows[2*i+1]
        remaining = max(rows, key=lambda r: value(r, R, mu, 3))
        assert remaining == rows[-1]
        count = 0
        while True:
            a, s, t = ref
            b, u, v = remaining
            lam = (a-b+(u-s)*mu) / (t-v)
            assert Q(1, 2) < lam < 1
            scores = [value(row, R, mu, lam) for row in rows]
            assert S-width*(S-1)*lam < max(scores)
            j = max(range(len(rows)), key=lambda l: (scores[l], rows[l][2]))
            if scores[j] == scores[2*i+1]:
                assert lam == Q(2*K+2*i, 4*K)
                break
            count += 1
            assert j % 2 == 1 and i < j//2 <= K
            remaining = rows[j]
            assert count < K
        assert count == (K-i).bit_length()-1


def angles(K):
    T = 10*K*K
    rows = fan_rows(K)
    R, _, S, width = constants(rows, T)
    assert S-width*(S-1) < 2*R
    assert all(value(row, R, 1, 1) == 2*R for row in rows)

    def derivative(j, d):
        _, s, t = rows[j]
        return -s*d[0]-t*d[1]

    for i in range(K//2, K):
        d = (-2*i-1, 1)
        j = min(range(K+1), key=lambda l: derivative(l, d))
        assert j == 0
        count = 0
        while True:
            _, s, t = rows[i]
            _, u, v = rows[j]
            normal = (s-u, t-v)
            trial = (-normal[1], normal[0])
            assert d[0]*trial[1]-d[1]*trial[0] < 0
            j = max(range(K+1), key=lambda l: (derivative(l, trial), derivative(l, d)))
            if j == i:
                break
            assert derivative(j, trial) > derivative(i, trial)
            count += 1
            assert 0 < j < i and count < K
        assert count == i.bit_length()-1


if __name__ == '__main__':
    check_paths()
    for k in (8, 10, 16, 30, 64):
        vertices(k)
        angles(k)
    print("The local scores and both types of intersection count agree.")
