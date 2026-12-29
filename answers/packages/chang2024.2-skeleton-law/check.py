"""Check the relaxed recurrence, inverse refinement and displayed integral constants."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, prod

from kernel import comparison, correction, integral


@cache
def one(c, j):
    trees = prod(range(1, 2*c-2, 2))
    if j < 2:
        return trees * (c-1 if j else 1)
    difference = sum(
        comb(j-1, d) * prod(range(1, 2*d, 2)) *
        (one(c-d, j-1-d) - one(c+1-d, j-1-d))
        for d in range(1, j)
    )
    assert difference % 2 == 0
    return (c+j-2)*one(c, j-1) + (j-1)*one(c, j-2) + difference//2


def weight(t, r, leaves):
    return Q(2**r, (r+1)*factorial(t)) * sum(
        comb(leaves, j)*one(t-r+1, r+1-j) for j in range(leaves+1)
    )


def words(m, pairs=(), free=(), cuts=()):
    """Index open ports by position, closed pairs by their order of completion."""
    i = 2*len(pairs) + len(free)
    if len(cuts) == m:
        yield pairs, cuts
    if len(pairs)+len(free) < m:
        yield from words(m, pairs, free + (i,), cuts)
    for j, start in enumerate(free):
        yield from words(m, pairs + ((start, i),), free[:j] + free[j+1:], cuts)
    if len(pairs) > len(cuts):
        yield from words(m, pairs, free, cuts + (i,))


def sectors(n):
    pooled = Counter()
    relaxed = 0
    for pairs, cuts in words(n-1):
        empty = [a == b for a, b in zip(cuts, cuts[1:] + (cuts[-1],))]
        complete, plain = [Q(1)], Q(1)
        for left, end in zip((0,) + cuts, cuts):
            for_dp = {left: [Q(1)]}
            ordinary = {left: Q(1)}
            for right in range(left+1, end+1):
                fin = int(right == end)
                for_dp[right] = [Q(0)] * (1+(right-left)//2)
                ordinary[right] = Q(0)
                for p in range(left, right):
                    internal = [i for i,(a,b) in enumerate(pairs) if p <= a and b < right]
                    t, r = right-p, len(internal)
                    leaves = fin + sum(empty[i] for i in internal)
                    full = weight(t, r, leaves)
                    ref = weight(t, 0, fin)
                    assert 0 < full <= ref
                    if r == 1:
                        assert full/ref == correction(t, fin, leaves-fin)
                    for d, v in enumerate(for_dp[p]):
                        for_dp[right][d+r] += full*v
                    ordinary[right] += ref*ordinary[p]
            nxt = [Q(0)] * (len(complete) + len(for_dp[end]) - 1)
            for j, u in enumerate(complete):
                for k, v in enumerate(for_dp[end]):
                    nxt[j+k] += u*v
            complete = nxt
            plain *= ordinary[end]
        relaxed += plain
        for i, x in enumerate(complete):
            pooled[i] += x*factorial(n)
    assert relaxed*factorial(n) == comparison(n)
    assert all(x.denominator == 1 for x in pooled.values())
    return pooled


def comparison_certificate():
    """Rational bounds for Corollary 7.5 of Pons Viver."""
    x = Q(1761, 500)
    assert x > 3 and (x-2)**3 - x == Q(461081, 125000000)
    assert 4*x/13 < Q(271, 250)
    omega = [Q(t * comb(2*t, t), 2**t) for t in range(32)]
    u = [Q(1)]
    for t in range(1, 32):
        u.append(sum(omega[j] * u[t-j] for j in range(1, t+1)))
    tail = Q(3, 4)**31
    upper = tail / (Q(1, 4)*(1-tail))
    for d in range(1, 31):
        p = omega[d+1] / u[d+1]
        assert 0 < p <= Q(3, 4)**d
        upper += sum(p**j/j for j in range(1, 101)) + p**101/(101*(1-p))
    assert upper < Q(627, 200)
    a = Q(271, 250)*Q(627, 200)
    assert a < 22
    assert sum(a**i/factorial(i) for i in range(21)) + a**21/factorial(21)/(1-a/22) < 30


def main():
    comparison_certificate()
    for n, expected, maximal in [(2, 10, 4), (3, 1587, 744),
                                  (4, 805224, 391980), (5, 838617330, 414789600)]:
        v = sectors(n)
        assert sum(v.values()) == expected
        assert v[0] == maximal
        print(n, [int(v[d]) for d in range(n)])
    a, b = integral(96, 256)
    x, y = integral()
    assert max(abs(x-a), abs(y-b)) < 1e-9
    assert 0 < b < a
    print("Matched-word totals agree with Table 1 and the scalar recurrence.")


if __name__ == "__main__":
    main()
