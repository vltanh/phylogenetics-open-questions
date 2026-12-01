from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from random import Random

from rate import (certified_tree, determinant, exact_errors, nj_certificate,
                  pair_determinants, rate_bound)


def signed(seq):
    if len(set(seq)) < len(seq):
        return 0
    return (-1)**sum(seq[i] > seq[j] for i, j in combinations(range(len(seq)), 2))


def check_signed(samples, k):
    n = len(samples)
    table = [[F(0) for _ in range(k)] for _ in range(k)]
    for i, j in samples:
        table[i][j] += F(1, n)
    observed = sum(signed([samples[s][0] for s in indices]) *
                   signed([samples[s][1] for s in indices])
                   for indices in combinations(range(n), k)) / F(comb(n, k))
    corrected = F(n**k, prod(range(n-k+1, n+1))) * determinant(table)
    assert observed == factorial(k)*corrected


def ordered_errors(p, target, n):
    ans = F(0)
    for word in product(p, repeat=n):
        q = {s: F(v,n) for s,v in Counter(word).items()}
        result = nj_certificate(pair_determinants(q, 4, 2), 4)
        if result is None or result[0] != target:
            ans += prod(p[s] for s in word)
    return ans


if __name__ == '__main__':
    rng = Random(11994)
    tests = 0
    for k in range(2, 5):
        for n in range(k,k+4):
            for _ in range(12):
                check_signed([(rng.randrange(k),rng.randrange(k)) for _ in range(n)], k)
                tests += 1
            check_signed([(i%k, (i+1)%k) for i in range(n)], k)
            tests += 1
    p = {(0,0,0,0):F(3,8), (1,1,1,1):F(3,8), (0,0,1,1):F(1,8), (1,1,0,0):F(1,8)}
    trace = nj_certificate(pair_determinants(p,4,2),4,F(11,10))
    assert trace[0] == ((0,1),) and trace[2] and trace[1] > 0
    for n in range(2,7):
        error, best, types = exact_errors(p,4,2,n)
        assert best/types <= error <= types*best
        if n <= 4:
            assert error == ordered_errors(p,trace[0],n)
    counts = {s:int(w*800_000) for s,w in p.items()}
    assert certified_tree(counts,4,2,F(11,10),F(1,100)) == trace[0]
    assert certified_tree(counts,4,2,F(3),F(1,100)) is None
    tie = {(0,0,0,0):F(1,2),(1,1,1,1):F(1,2)}
    assert nj_certificate(pair_determinants(tie,4,2),4,F(11,10))[1:] == (0,False)
    assert nj_certificate(pair_determinants({(1,0,0,1):F(1)},4,2),4) is None
    assert 0 < rate_bound(min(pair_determinants(p,4,2).values()),trace[1],2,6,10000) < 1
    print(f"{tests} determinant identities, five type bounds, three direct ordered-sample "
          "comparisons, and strict, singular, tied and abstaining NJ cases passed.")
