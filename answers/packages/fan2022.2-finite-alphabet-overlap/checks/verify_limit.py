"""Exact finite identities and Gaussian-limit numerical examples."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import asin, pi

import numpy as np

from exact_limit import boundary_weights, contexts, covariance, covariance_terms, free_words, imbalance, limiting_tv


def analyze(alphabet, columns, k):
    rows = tuple(zip(*columns))
    full = tuple(
        sum(row[j:j+k] == w for j in range(len(row)-k+1))
        for _, row in enumerate(rows) for w in product(alphabet, repeat=k)
    )
    free = tuple(
        sum(rows[i][j:j+k] == w for j in range(len(columns)-k+1))
        for i, w in free_words(alphabet, len(rows), k, alphabet[0])
    )
    h = k-1
    delta = imbalance(tuple(row[:h] for row in rows), tuple(row[len(row)-h:] for row in rows))
    return full, free, delta


def check_quotient_and_covariance():
    alphabet = tuple(range(2))
    p = dict(zip(product(alphabet, repeat=2), map(Fraction, ("1/5","1/4","1/3","13/60"))))
    for k in (1,2,3):
        rows = []
        by_full, by_quotient = {}, {}
        for columns in product(p, repeat=5):
            full, free, delta = analyze(alphabet, columns, k)
            assert by_full.setdefault(full, (free,delta)) == (free,delta)
            assert by_quotient.setdefault((free,delta), full) == full
            prob = Fraction(1)
            for col in columns:
                prob *= p[col]
            rows.append((free,prob))
        free_words_here, means, lags = covariance_terms(alphabet, p, k, alphabet[0])
        length = 6-k
        for i,j in product(range(len(free_words_here)), repeat=2):
            finite = sum(pr*(w[i]-length*means[i])*(w[j]-length*means[j]) for w,pr in rows)
            lag_sum = length*lags[0][i][j]
            for h in range(1,k):
                lag_sum += (length-h)*(lags[h][i][j]+lags[h][j][i])
            assert finite == lag_sum


def check_boundary_recovery():
    for alphabet, growth, taxa in ((tuple(range(3)),1,2), (tuple(range(2)),2,2)):
        cols = tuple(product(alphabet, repeat=taxa))
        total = sum(range(1,len(cols)+1))
        p = {x:Fraction(i+1,total) for i,x in enumerate(cols)}
        weights = contexts(alphabet,p,growth)
        blocks = boundary_weights(alphabet,p,growth)
        words = list(product(alphabet,repeat=growth))
        for x,mass in weights.items():
            y,z = zip(*(tuple(w for w in words if w != xi)[:2] for xi in x))
            xy = blocks[imbalance(x,y)]
            xz = blocks[imbalance(x,z)]
            yz = blocks[imbalance(y,z)]
            assert mass*mass == xy*xz/yz
    # Pairwise and one-row marginals agree but a higher-row interaction differs.
    alphabet = tuple(range(3))
    directions = (1,-1,0)
    p, q = {}, {}
    for i,j,k in product(alphabet, repeat=3):
        p[i,j,k] = Fraction(1,27)
        q[i,j,k] = Fraction(2 + directions[i]*directions[j]*directions[k],54)
    np.testing.assert_array_equal(covariance(alphabet,p,2,0), covariance(alphabet,q,2,0))
    first = boundary_weights(alphabet,p,1)
    second = boundary_weights(alphabet,q,1)
    limit = sum(abs(first[key]-second[key]) for key in first) / 2
    assert limit == Fraction(4,81)


def check_binary_gaussian_limit():
    alphabet = tuple(range(2))
    rho = .5
    p = {(a,b):(1+rho*(1 if a==b else -1))/4 for a,b in product(alphabet,repeat=2)}
    q = {(a,b):(1-rho*(1 if a==b else -1))/4 for a,b in product(alphabet,repeat=2)}
    predicted = 2*asin(rho)/pi
    approx, radius = limiting_tv(alphabet,p,q,1,0,80000)
    assert abs(approx-predicted) < radius

    first, second = np.ones((1,1)), np.ones((1,1))
    failures = []
    for n in range(1,257):
        def step(previous, model):
            out = np.zeros((len(previous)+1,)*2)
            for (a,b), w in model.items():
                out[a:a+n,b:b+n] += w*previous
            return out
        first, second = step(first,p), step(second,q)
        if n in (16,32,64,128,256):
            tv = abs(first-second).sum()/2
            failures.append(abs(tv-predicted))
    assert failures[-1] < failures[0]
    assert failures[-1] < .004


if __name__ == "__main__":
    check_quotient_and_covariance()
    check_boundary_recovery()
    check_binary_gaussian_limit()
    print("3,072 exact observation encodings, 84 covariance identities,")
    print("25 exact endpoint recoveries, one higher-order collision of covariances,")
    print("and five finite-to-limit binary TV comparisons passed.")
