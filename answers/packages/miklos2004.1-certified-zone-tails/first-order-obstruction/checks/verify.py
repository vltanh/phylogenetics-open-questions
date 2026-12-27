"""Exact checks of the embedded-window tail and the rank witness constants."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def rank_and_det(matrix):
    rows = [row.copy() for row in matrix]
    rank = 0
    determinant = F(1)
    for column in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        if pivot != rank:
            rows[rank], rows[pivot] = rows[pivot], rows[rank]
            determinant = -determinant
        lead = rows[rank][column]
        determinant *= lead
        for i in range(rank + 1, len(rows)):
            multiplier = rows[i][column] / lead
            rows[i] = [a - multiplier*b for a, b in zip(rows[i], rows[rank])]
        rank += 1
    return rank, determinant if rank == len(rows) else F(0)


def hankel(m, f):
    return [[f(i+j+1) for j in range(m)] for i in range(m)]


def elementary(k):
    return F(2, k*(k+1)*(k+2))


def heavy_derivative(gamma, n):
    return (1-gamma)*gamma**n/n


def main():
    for n in range(1, 31):
        for upper in (n, n+1, n+13, n+70):
            total = sum((k-n+1)*elementary(k) for k in range(n, upper+1))
            remainder = F(1, upper+1) + (upper-n+1)*F(1, (upper+1)*(upper+2))
            assert total + remainder == F(1, n)
        assert F(1, n) - 2*F(1, n+1) + F(1, n+2) == elementary(n)

    for gamma in (F(1, 4), F(1, 2), F(5, 7)):
        for m in range(1, 10):
            G = hankel(m, lambda n: heavy_derivative(gamma, n))
            rank, determinant = rank_and_det(G)
            cauchy = F(prod((j-i)**2 for i, j in combinations(range(m), 2)),
                       prod(i+j+1 for i, j in product(range(m), repeat=2)))
            assert rank == m
            assert determinant == (1-gamma)**m * gamma**(m*m) * cauchy
            trace = sum(G[i][i] for i in range(m))
            assert determinant / (2*m*trace**(m-1)) > 0

    atoms = [(F(0), F(3)), (F(1, 3), F(1)), (F(2, 3), F(2))]
    gamma = F(2, 3)
    def mixture_derivative(n):
        return (1-gamma)*gamma**n * sum(w*x**(n-1)/(1-x)**2 for x, w in atoms)
    for m in range(1, 9):
        assert rank_and_det(hankel(m, mixture_derivative))[0] == min(m, len(atoms))
    print("Verified boundary tails, exact Hilbert determinants, and finite-mixture ranks.")


if __name__ == "__main__":
    main()
