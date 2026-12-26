"""Exact independent checks of the signed-sum certificate and power bound.

Finite checks supplement, rather than replace, the general second-moment proof.
No Lean compiler is invoked.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb


def certificate(rows, dimension):
    total = [sum(row[j] for row in rows) for j in range(dimension)]
    score = sum(map(abs, total))
    energy = sum(x*x for row in rows for x in row)
    return Q(1) if score == 0 else min(Q(1), Q(dimension*energy, score*score))


def deterministic_checks():
    cases = 0
    for d in (0, 1, 2):
        vectors = [v for v in product((-1, 0, 1), repeat=d)
                   if sum(map(abs, v)) <= 1]
        for n in range(5):
            for rows in product(vectors, repeat=n):
                observed = sum(abs(sum(row[j] for row in rows)) for j in range(d))
                energy = sum(x*x for row in rows for x in row)
                tail = square_total = 0
                for signs in product((-1, 1), repeat=n):
                    v = [sum(s*row[j] for s, row in zip(signs, rows)) for j in range(d)]
                    tail += sum(map(abs, v)) >= observed
                    square_total += sum(x*x for x in v)
                assert square_total == (2**n)*energy
                assert Q(tail, 2**n) <= certificate(rows, d)
                cases += 1
    return cases


def power_checks():
    cases = 0
    for p in (Q(3, 4), Q(4, 5), Q(9, 10)):
        delta = 2*p-1
        for n in (32, 64, 128, 256):
            beta = Q(4, n)/(delta*delta)
            for alpha in (Q(1, 2), Q(1, 4), Q(1, 10)):
                if alpha < beta:
                    continue
                failure = Q(0)
                for k in range(n+1):
                    score = abs(2*k-n)
                    upper = Q(1) if score == 0 else min(Q(1), Q(n, score*score))
                    if upper > alpha:
                        failure += comb(n, k)*p**k*(1-p)**(n-k)
                assert failure <= beta
                cases += 1
    return cases


def main():
    print({'signed_sum_certificates': deterministic_checks(),
           'exact_binomial_power_bounds': power_checks()})


if __name__ == '__main__':
    main()
