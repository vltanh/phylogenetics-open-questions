"""Exact calculations for inherited fragment rates. Run with assertions enabled."""

from fractions import Fraction as F
from itertools import product
from math import comb

# Keys are powers of the prefix and suffix variables. The length distribution
# uses the prefix variable alone. All products use a total degree cutoff.
CAP = 19
ONE = {(0, 0): F(1)}


def add(*terms):
    out = {}
    for a in terms:
        for key, v in a.items():
            out[key] = out.get(key, 0) + v
    return {ij: v for ij, v in out.items() if v}


def scale(a, c):
    return {ij: c * v for ij, v in a.items() if c * v}


def mul(*terms):
    ans = ONE
    for a in terms:
        out = {}
        for (i, j), u in ans.items():
            for (h, l), v in a.items():
                if i + j + h + l <= CAP:
                    key = i + h, j + l
                    out[key] = out.get(key, 0) + u * v
        ans = {ij: v for ij, v in out.items() if v}
    return ans


def div(a, b):
    """Formal division at the origin."""
    c = b[0, 0]
    q = {}
    for n in range(CAP + 1):
        for i in range(n + 1):
            j = n - i
            v = a.get((i, j), F(0))
            for (h, l), u in b.items():
                if h + l and h <= i and l <= j:
                    v -= u * q.get((i - h, j - l), 0)
            if v:
                q[i, j] = v / c
    return q


def swap(a):
    return {(j, i): v for (i, j), v in a.items()}


def at(a, z):
    return add(*({(0, j): v * z**i} for (i, j), v in a.items()))


def value(a, z):
    return at(a, z).get((0, 0), F(0))


def flat(a):
    return add(*({(i + j, 0): v} for (i, j), v in a.items()))


def join(left, right):
    """Concatenate independent words and track expected purine indicators."""
    a, b = left
    c, d = right
    return mul(a, c), add(mul(b, swap(c)), mul(a, d))


def mixture(*choices):
    return tuple(add(*(scale(law[i], p) for p, law in choices)) for i in (0, 1))


def word(probs):
    n = len(probs)
    return {(n, 0): F(1)}, {(i, n - i - 1): v for i, v in enumerate(probs)}


def population(blocks, p, r, k, a, s):
    # Sum over surviving births, drawing each length independently. Keep
    # lengths through CAP+1 for the last marked coefficient.
    geom = mixture(*(((1-r)*r**(i-1), word([p]*i)) for i in range(1, CAP+2)))
    births = word([])
    cases = []
    for j in range(CAP+2):
        cases.append(((1-k)*k**j, births))
        births = join(births, geom)
    extra = mixture(*cases)
    whole = extra
    for block in blocks:
        survivor = word([p+x for x in block])
        link = mixture((a, word([])), (1-a-s, join(geom, extra)),
                       (s, join(survivor, extra)))
        whole = join(whole, link)
    return whole


def recover(lengths, marks, m, theta, r, a, s):
    # The pole and the indel parameters are supplied for this calculation.
    k = (theta-r)/(1-r)
    rho = 1/theta
    B = add(ONE, {(1, 0): -theta})
    I = scale(add(ONE, {(1, 0): -r}), 1-k)
    U = mul(lengths, *([B]*(m+1)))
    assert value(U, rho) > 0 and U[0, 0] == (1-k)*a**m
    D = max(i for i, j in U)
    assert (D <= m) == (r == 0)
    if r:
        assert abs(U[D, 0]) == ((1-k)*r)**(m+1)*s**m
    T = mul(flat(marks), *([B]*(m+2)))
    p = value(T, rho)/((m+1)*theta*value(U, rho))
    P = div(U, I)
    if not m:
        assert P == ONE
        return p, [], D
    offsets = {(i, n-1-i): v for (n, _), v in lengths.items() for i in range(n)}
    M = add(marks, scale(offsets, -p))
    # Offsets at total degree CAP require the length law at CAP+1.
    Q = div(mul(M, *([B, swap(B)]*m)), scale(mul(I, swap(I)), s))
    Q = {ij: x for ij, x in Q.items() if sum(ij) < CAP}
    out = []
    for h in reversed(range(m)):
        E = div(at(Q, rho), mul(*([swap(B)]*h)))
        d = max(j for i, j in E)
        A = add(scale(B, a), {(1, 0): (1-a-s)*(1-r)*(1-k)},
                scale(mul({(d+1, 0): F(1)}, I), s))
        P = div(P, A)
        denom = value(P, rho)
        letters = {(d-j, j): E[0, j]/(rho**(d-j)*denom) for j in range(d+1)}
        out.append([letters[i, d-i] for i in range(d+1)])
        last = mul(P, letters, *([swap(B)]*h))
        Q = div(add(Q, scale(last, -1)), mul(B, swap(A)))
    assert P == ONE and not Q
    return p, out[::-1], D


def paired():
    # Enumerate the purine states at a split with a surviving ancestral
    # fragment and a new fragment. The latter shares a single class draw.
    p, q = F(2, 5), F(1, 3)
    slow, fast = F(1, 2), F(1, 4)
    stem, survival = F(1, 4), F(3, 5)
    z = [(1-p)*slow, -p*slow]
    moments = []
    for j in (1, 2, 3):
        root = stem*slow**(2*j)*(2*p*(1-p)+(1-2*p)*sum(z)+2*z[0]*z[1])
        joint = F(0)
        for live, survive in [(True, stem), (False, 1-stem)]:
            for rate, prior in [(slow, q), (fast, 1-q)]:
                probs = ([p+v for v in z] if live else []) + [p, p]
                speeds = ([slow]*2 if live else []) + [rate, rate]
                for state in product([0, 1], repeat=len(probs)):
                    pr, mu = survive*prior, F(0)
                    for bit, prob, speed in zip(state, probs, speeds):
                        pr *= prob if bit else 1-prob
                        mu += (bit-p)*speed**j
                    joint += pr*(survival**j*mu)**2
        moment = (joint/survival**(2*j)-root)/(2*p*(1-p))
        assert moment == q*slow**(2*j)+(1-q)*fast**(2*j)
        moments.append(moment)
    a, b, c = moments
    assert b > a*a
    total = (c-a*b)/(b-a*a)
    assert total == slow**2+fast**2 and total*a-b == slow**2*fast**2
    assert (a-fast**2)/(slow**2-fast**2) == q


def check():
    paired()
    p = F(2, 5)
    x, y = (1-p)*F(1, 2), -p*F(1, 4)
    for r, k in product([F(0), F(1, 100), F(2, 3)], [F(1, 3), F(1, 4)]):
        a = 2*k
        s = ((1-a)/(1-k))**2
        theta = r+k*(1-r)
        roots = [[], [[x]], [[x], [y], [y], [x]]]
        if r:
            roots += [[[x, x], [y], [y, y, y]], [[y], [x, x], [y, y]], [[x, x, x, x]]]
        for blocks in roots:
            n = sum(map(len, blocks))
            m = len(blocks)
            assert n+2*m+2 < CAP
            L, M = population(blocks, p, r, k, a, s)
            pi, got, degree = recover(L, M, m, theta, r, a, s)
            assert pi == p and got == blocks
            assert degree == (1+n+m if r else (0 if k+a == 1 else m))
            # A change of the pole has a nonzero first-order residual.
            e = m+1
            D = degree+1
            derivative = sum(-j*comb(e, j)*(-theta)**(j-1)*L.get((D-j, 0), 0)
                             for j in range(1, e+1))
            assert derivative != 0
    # Shared and independent class draws have different likelihoods.
    assert (F(1, 2)*F(3, 4)**2 + F(1, 2)*F(1, 4)**2) != F(1, 2)**2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
    print("Exact fragment calculations passed")
