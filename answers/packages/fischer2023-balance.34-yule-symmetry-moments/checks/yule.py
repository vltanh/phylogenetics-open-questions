"""Exact integer sums of powers of the ranked-history multiplicities of Yule shapes."""
import argparse
from fractions import Fraction
from math import comb, factorial


def moment_rows(limit, order=2):
    if limit < 1 or order < 0:
        raise ValueError("positive leaf count and nonnegative order required")
    binom = [[comb(k, l) for l in range(k+1)] for k in range(order+1)]
    q = 1 << (limit.bit_length()-1)
    rows = {}
    while q:
        row = [None, [1] + [0]*order]
        for n in range(2, limit//q+1):
            acc = [0]*(order+1)
            interleavings = 1
            for i in range(1, n//2+1):
                left, right = row[i], row[n-i]
                c = interleavings**q
                oriented = c << (q-1 if i*2 == n else q)
                for k, weights in enumerate(binom):
                    acc[k] += oriented * sum(weight*left[l]*right[k-l]
                                             for l,weight in enumerate(weights))
                if i*2 == n:
                    collision = rows[2*q][i]
                    for k, weights in enumerate(binom):
                        corrected = sum(weight*(1 << l)*collision[l]
                                        for l,weight in enumerate(weights))
                        acc[k] += c*(corrected - (collision[k] << (q-1+k)))
                interleavings = interleavings*(n-1-i)//i
            assert all(x >= 0 for x in acc)
            row.append(acc)
        rows[q] = row
        q //= 2
    return rows


def moments(n, row):
    a,b,c = row[:3]
    return Fraction((n-1)*a-b,a), Fraction(c*a-b*b,a*a)


def mean_slope(rows, limit):
    partial = Fraction(0)
    for n in range(2, limit+1, 2):
        m = n//2
        collision = Fraction(rows[2][m][0], factorial(m-1)**2)
        partial += 2*collision/(n*(n+1)*(n-1))
    return partial, partial+Fraction(1,limit*(limit+1))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('leaves',type=int)
    n = parser.parse_args().leaves
    table = moment_rows(n)
    mean,var = moments(n,table[1][n])
    print(f"Mean\n{mean}\nVariance\n{var}")
