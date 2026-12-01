from collections import Counter
from fractions import Fraction
from math import factorial
from yule import moment_rows, moments, mean_slope


def grow(tree):
    """Yield one offspring tree per possible leaf splitting event."""
    if not tree:
        yield ((),())
        return
    for i in (0,1):
        for augmented in grow(tree[i]):
            yield tuple(sorted((augmented,tree[1-i])))


def symmetry(tree):
    return sum(map(symmetry,tree)) + (len(tree) == 2 and tree[0] == tree[1])


if __name__ == '__main__':
    rows = moment_rows(256,2)
    small = moment_rows(64,4)
    yule = Counter({():1})
    for n in range(1, 14):
        assert sum(yule.values()) == factorial(n-1)
        for q, table in small.items():
            if q*n <= 64:
                for k in range(5):
                    exact = sum(histories**q * symmetry(shape)**k for shape,histories in yule.items())
                    assert table[n][k] == exact, (n,q,k)
        new = Counter()
        for shape,weight in yule.items():
            for child in grow(shape):
                new[child] += weight
        yule = new
    for n in range(1,257):
        assert rows[1][n][0] == factorial(n-1)
    assert moments(4, rows[1][4]) == (Fraction(4,3),Fraction(8,9))
    for n in [4,8,64,256]:
        mean, variance = moments(n,rows[1][n])
        print(n, f'{float(mean):.12f}', f'{float(variance):.12f}')
    low,high = mean_slope(rows,256)
    print("Symmetry-count slope", float(low), float(high))
    # Uniform-model series F(1/4,1/4), degrees 1 through 5.
    # Sizes 4 and 5 have counts {1,3} and {1,2,3}, respectively.
    pda_low = sum(Fraction(1, 4**(n+k)) for n, counts in enumerate(
        [[],[0],[1],[1],[1,3],[1,2,3]]) for k in counts)
    assert pda_low + Fraction(1,64) < Fraction(29,100)
    assert Fraction(3795493, 10**7) < low < high < Fraction(3795646, 10**7)
