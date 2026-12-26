#!/usr/bin/env python3
"""Exact independent checks of the paper's identities. No floating point or Lean invocation."""
from __future__ import annotations
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import factorial
import json


def canon(blocks):
    return tuple(sorted(tuple(sorted(b)) for b in blocks))


def coarsen(P, i, j):
    return canon([P[t] for t in range(len(P)) if t not in (i, j)] + [P[i] + P[j]])


@lru_cache(None)
def suffixes(P):
    if len(P) == 1:
        return ((P,),)
    return tuple((P,) + suffix for i, j in combinations(range(len(P)), 2)
                 for suffix in suffixes(coarsen(P, i, j)))


def histories(n):
    return suffixes(tuple((i,) for i in range(n)))


def refines(P, R):
    target = {x: i for i, block in enumerate(R) for x in block}
    return all(len({target[x] for x in b}) == 1 for b in P)


def compatible(P, R):
    return refines(P, R) or refines(R, P)


def subsets(xs):
    xs = tuple(xs)
    for mask in range(1 << len(xs)):
        yield tuple(x for i, x in enumerate(xs) if mask >> i & 1)


def all_partitions(n):
    if n == 0:
        return ((),)
    out = []
    for P in all_partitions(n - 1):
        out.append(canon(P + ((n - 1,),)))
        for j in range(len(P)):
            out.append(canon(P[:j] + (P[j] + (n - 1,),) + P[j + 1:]))
    return tuple(out)


def root_cut_probability(P, n):
    # Enumerate actual unions of blocks and use the independent root-cut law.
    ans = Q(0)
    for chosen in subsets(P):
        s = sum(map(len, chosen))
        if 0 < s < n:
            choose = factorial(n) // factorial(s) // factorial(n-s)
            ans += Q(1, (n-1)*choose)
    return ans


def cone_test(A, B, p, q):
    # Independent-set criterion: for each C take the largest compatible D.
    m = len(p)
    for C in subsets(range(m)):
        D = [j for j in range(m) if all(compatible(A[i+1], B[j+1]) for i in C)]
        if sum((p[i] for i in C), Q(0)) + sum((q[j] for j in D), Q(0)) > 1:
            return False
    return True


def peripheral(n, k):
    return tuple(i for i in range(1, n-1) if i < k or i > n-k)


def good(A, B, n, k):
    return not any((refines(A[1], B[n-k]), refines(B[1], A[n-k]),
                    refines(B[k], A[n-2]), refines(A[k], B[n-2])))


def failure_bound(n, k):
    if not 2 <= k <= n // 2:
        raise ValueError('require 2 <= k <= n/2')
    return (Q(4*(n-k), (k+1)*(n-1)) + Q(4*(n-k-1), (k+2)*(n-1))
            + Q(4*k-6, n-2))


def cube_failure_bound(n, k):
    d = n+4-4*k
    if not 2 <= k <= n//2 or d <= 0:
        raise ValueError('require 2 <= k <= n/2 and n+4-4k > 0')
    return (Q(4*(n-k), (k+1)*(n-1)) + Q(4*(n-k-1), (k+2)*(n-1))
            + Q(8*(n-2), 5*d*d))


def run():
    counts = Counter()
    for n in range(3, 7):
        H = histories(n)
        hn = factorial(n)*factorial(n-1)//2**(n-1)
        assert len(H) == hn
        root_counts = Counter()
        for A in H:
            for block in A[n-2]:
                root_counts[len(block)] += 1
        for s in range(1, n):
            assert Q(root_counts[s], 2*hn) == Q(1, n-1)
            counts['oriented_root_sizes'] += 1
        for k in range(1, n+1):
            same = sum(any(0 in b and 1 in b for b in A[n-k]) for A in H)
            assert Q(same, hn) == Q(2*(n-k), (k+1)*(n-1))
            counts['first_pair_tails'] += 1

    for n in range(2, 8):
        for P in all_partitions(n):
            k = n-len(P)
            if len(P) < 2:
                continue
            actual = root_cut_probability(P, n)
            sharp = Q(2*(n-k-1), (k+2)*(n-1))
            assert actual <= sharp
            if sorted(map(len, P)) == [1]*(n-k-1) + [k+1]:
                assert actual == sharp
                counts['root_cut_sharpness'] += 1
            counts['root_cut_partitions'] += 1

    for a, b, num in product(range(9), range(9), range(17)):
        u = Q(num, 16); v = 1-u
        phi = lambda d: u**d+v**d
        assert phi(a+b+1)-phi(a+1)*phi(b+1) == u*v*(u**a-v**a)*(u**b-v**b)
        assert phi(a+1)*phi(b+1) <= phi(a+b+1)
        counts['polynomial_identities'] += 1

    # All ordered history pairs through five taxa; no geometry code is shared with Lean.
    for n in (3, 4, 5):
        H = histories(n)
        m = n-2
        for aidx, A in enumerate(H):
            for bidx, B in enumerate(H):
                rawp = [Q(1+((aidx+3*i) % 7)) for i in range(m)]
                rawq = [Q(1+((bidx+5*i) % 11)) for i in range(m)]
                p = [x*x / sum(t*t for t in rawp) for x in rawp]
                q = [x*x / sum(t*t for t in rawq) for x in rawq]
                criterion = cone_test(A, B, p, q)
                for k in range(2, n//2+1):
                    I = peripheral(n, k)
                    assert len(I) == 2*k-3
                    G = good(A, B, n, k)
                    if G:
                        for i in range(1, n-1):
                            for j in range(1, n-1):
                                if compatible(A[i], B[j]):
                                    assert i in I and j in I
                        assert set(A[1:-1]).isdisjoint(B[1:-1])
                        counts['good_history_pairs'] += 1
                    bads = sum((refines(A[1], B[n-k]), refines(B[1], A[n-k]),
                                refines(B[k], A[n-2]), refines(A[k], B[n-2])))
                    Z = sum((p[i-1]+q[i-1] for i in I), Q(0))
                    assert int(not criterion) <= bads+Z
                    if G and Z <= 1:
                        assert criterion
                    counts['pointwise_certificates'] += 1
                    d = n+4-4*k
                    if d > 0:
                        mean = Q(d,3)
                        Du = sum(x*x for x in rawp)-2*sum(rawp[i-1]**2 for i in I)
                        Dv = sum(x*x for x in rawq)-2*sum(rawq[i-1]**2 for i in I)
                        square_certificate = ((Du-mean)**2+(Dv-mean)**2)/mean**2
                        assert int(not criterion) <= bads+square_certificate
                        assert (sum((p[i-1] for i in I),Q(0)) <= Q(1,2)) == (Du >= 0)
                        counts['cube_pointwise_certificates'] += 1
                counts['independent_cone_tests'] += 1
        if n == 3:
            one = [Q(1)]
            prob = Q(sum(cone_test(A,B,one,one) for A in H for B in H), len(H)**2)
            assert prob == Q(2,3)

    for r in range(2, 101):
        for extra in (0, 1, r, r*r):
            n = r*r+2+extra
            assert 2*r <= n
            assert failure_bound(n, r) <= Q(12, r)
            counts['modulus_checks'] += 1
    # Actual polynomial integrals for the squared continuous-uniform variable.
    assert Q(1,3) == Q(1,2+1)
    assert Q(1,5)-Q(2,3)*Q(1,3)+Q(1,9) == Q(4,45)
    counts['cube_uniform_moments'] += 1

    # Generic signed-sum variance checked on independent finite product laws.
    values = [Q(0),Q(1,4),Q(1)]
    mean, variance = Q(5,12), Q(13,72)
    for m in range(1,7):
        outcomes = tuple(product(values, repeat=m))
        for inside in range(m+1):
            delta = (m-2*inside)*mean
            Ds = [sum(xs)-2*sum(xs[:inside]) for xs in outcomes]
            assert sum(Ds)/len(Ds) == delta
            assert sum((D-delta)**2 for D in Ds)/len(Ds) == m*variance
            counts['cube_tensor_moments'] += 1

    for n in range(6,10001):
        k = n//6+1
        assert 2 <= k and 2*k <= n
        assert Q(n,6) <= k <= Q(n,6)+1
        assert n+4-4*k >= Q(n,3)
        assert cube_failure_bound(n,k) <= Q(272,5*(n-1))
        counts['cube_linear_rate_checks'] += 1
    return dict(counts)


if __name__ == '__main__':
    print(json.dumps(run(), indent=2, sort_keys=True))
