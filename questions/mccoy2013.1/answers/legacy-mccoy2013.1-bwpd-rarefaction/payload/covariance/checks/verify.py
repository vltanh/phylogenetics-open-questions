#!/usr/bin/env python3
"""Exact finite-population pair moments and exhaustive independent checks.

The numerical kernel uses cut sizes and their nested/disjoint relationship,
not enumeration of samples.  Enumeration appears only in the independent tests.
Fractions give exact answers for integer powers; noninteger powers use float.
"""
from fractions import Fraction
from itertools import combinations
from math import comb, isclose


def choose_row(n, m):
    """C(n,k), 0<=k<=m, with zero padding; O(m) exact arithmetic."""
    if n < 0 or m < 0:
        raise ValueError("nonnegative binomial arguments required")
    ans = [1]
    for k in range(1, m + 1):
        ans.append(ans[-1] * (n-k+1) // k if k <= n else 0)
    return ans


def balance(theta, m, k):
    if k == 0 or k >= m:
        return Fraction(0)
    q = Fraction(2 * min(k, m-k), m)
    if int(theta) == theta:
        return q ** int(theta)
    return float(q) ** theta


def mean(N, a, m, f):
    if not 0 <= a <= N or not 0 <= m <= N:
        raise ValueError("need 0<=a<=N and 0<=m<=N")
    c, d = choose_row(a, m), choose_row(N-a, m)
    return sum((Fraction(c[k] * d[m-k], comb(N, m)) * f(k)
                for k in range(m+1)), Fraction(0))


def pair_moment(N, a, b, m, f, g, relation):
    """E[f(K_A) g(K_B)] for two compatible cuts.

    relation='disjoint', 'b_in_a', or 'a_in_b'. Numeric counts alone do not
    establish a relationship; the caller must obtain it from the reference tree.
    Each call uses O(m^2) arithmetic and O(m) temporary storage.
    """
    if not (0 <= a <= N and 0 <= b <= N and 0 <= m <= N):
        raise ValueError("invalid population, cut or sample size")
    if relation == 'a_in_b':
        return pair_moment(N, b, a, m, g, f, 'b_in_a')
    den = comb(N, m)
    if relation == 'disjoint':
        if a+b > N:
            raise ValueError("disjoint cut sizes exceed population")
        ac, bc, rest = choose_row(a, m), choose_row(b, m), choose_row(N-a-b, m)
        return sum((Fraction(ac[k]*bc[j]*rest[m-k-j], den)*f(k)*g(j)
                    for k in range(m+1) for j in range(m-k+1)), Fraction(0))
    if relation == 'b_in_a':
        if b > a:
            raise ValueError("nested cut has larger inner size")
        bc, diff, rest = choose_row(b, m), choose_row(a-b, m), choose_row(N-a, m)
        return sum((Fraction(bc[j]*diff[k-j]*rest[m-k], den)*f(k)*g(j)
                    for k in range(m+1) for j in range(k+1)), Fraction(0))
    raise ValueError("unknown cut relationship")


def relation(A, B):
    if A.isdisjoint(B):
        return 'disjoint'
    if B <= A:
        return 'b_in_a'
    if A <= B:
        return 'a_in_b'
    raise ValueError("cuts are not compatible")


def covariance(N, m, cuts, lengths, fs, gs=None):
    """Example adapter for explicitly stored read sets.

    Large applications should call pair_moment with preprocessed tree counts
    and ancestor relationships instead of materializing read sets per edge.
    """
    gs = fs if gs is None else gs
    left = [mean(N, len(A), m, f) for A, f in zip(cuts, fs)]
    right = [mean(N, len(A), m, g) for A, g in zip(cuts, gs)]
    mat = [[pair_moment(N, len(A), len(B), m, fs[i], gs[j], relation(A, B))
            - left[i]*right[j] for j, B in enumerate(cuts)] for i, A in enumerate(cuts)]
    total = sum((lengths[i]*lengths[j]*mat[i][j]
                 for i in range(len(cuts)) for j in range(len(cuts))), Fraction(0))
    return sum((w*x for w,x in zip(lengths,left)),Fraction(0)), total, mat


def assert_equal(x, y):
    if isinstance(x, Fraction) and isinstance(y, Fraction):
        assert x == y, (x,y)
    else:
        assert isclose(float(x), float(y), rel_tol=3e-12, abs_tol=3e-12), (x,y)


def verify():
    checks = 0
    for N in range(1,8):
        U = frozenset(range(N))
        for m in range(N+1):
            samples = [frozenset(x) for x in combinations(U,m)]
            for a in range(N+1):
                A = frozenset(range(a))
                for theta in (0,1,.5):
                    f = lambda k, theta=theta: balance(theta,m,k)
                    brute = sum((f(len(S&A)) for S in samples),Fraction(0))/len(samples)
                    assert_equal(mean(N,a,m,f),brute)
                    checks += 1
                for b in range(N+1):
                    cases = []
                    if b <= a: cases.append((frozenset(range(b)),'b_in_a'))
                    if a+b <= N: cases.append((frozenset(range(a,a+b)),'disjoint'))
                    for B, rel in cases:
                        for theta, phi in ((0,0),(1,1),(.5,1),(0,.5)):
                            f = lambda k, theta=theta: balance(theta,m,k)
                            g = lambda k, phi=phi: balance(phi,m,k)
                            brute = sum((f(len(S&A))*g(len(S&B)) for S in samples),Fraction(0))/len(samples)
                            assert_equal(pair_moment(N,a,b,m,f,g,rel),brute)
                            # Reverse orientation tests the third branch of pairMoment.
                            assert_equal(pair_moment(N,b,a,m,g,f,'a_in_b' if rel=='b_in_a' else rel),brute)
                            checks += 2
    cuts = [frozenset(range(2)), frozenset(range(2,4)), frozenset(range(4))]
    lengths = [Fraction(1),Fraction(1),Fraction(1)]
    f = lambda k: balance(1,3,k)
    mu, var, mat = covariance(6,3,cuts,lengths,[f]*3)
    samples = [frozenset(s) for s in combinations(range(6),3)]
    values = [sum((f(len(S&A)) for A in cuts),Fraction(0)) for S in samples]
    brute_mu = sum(values,Fraction(0))/len(values)
    brute_var = sum(((v-brute_mu)**2 for v in values),Fraction(0))/len(values)
    assert mu == brute_mu == Fraction(8,5)
    assert var == brute_var == Fraction(8,75)
    independent = sum((mat[i][i] for i in range(3)),Fraction(0))
    assert independent == Fraction(16,75)
    for t in (Fraction(1,10),Fraction(1,3),Fraction(1,2),Fraction(1)):
        tail = Fraction(sum(abs(v-mu)>=t for v in values),len(values))
        assert tail <= var/t**2
        checks += 1
    print(f'{checks} independent exact/numeric comparisons passed')
    print(f'Example N=6, m=3, theta=1: mean={mu}, variance={var}; sum of individual variances={independent}')
    print('Exact checks use Fraction; theta=1/2 checks use double precision with tolerance 3e-12.')

if __name__ == '__main__':
    verify()
