"""Check all literal five-taxon restrictions through ten leaves and the rational certificate."""
from fractions import Fraction
from pathlib import Path
import re
from functools import cache
from itertools import combinations
from math import comb

LEAF = ()
CHERRY = (LEAF, LEAF)
QUARTET = (CHERRY, CHERRY)
TARGET = (LEAF, QUARTET)


def node(left, right):
    return tuple(sorted((left, right)))


@cache
def shapes(n):
    if n == 1:
        return (LEAF,)
    return tuple(sorted({node(left, right) for k in range(1, n // 2 + 1)
                         for left in shapes(k) for right in shapes(n - k)}))


@cache
def leaves(tree):
    return sum(map(leaves, tree)) if tree else 1


def restriction(tree, chosen, offset=0):
    if not tree:
        return LEAF if offset in chosen else None
    left, right = tree
    a = restriction(left, chosen, offset)
    b = restriction(right, chosen, offset + leaves(left))
    if a is None:
        return b
    if b is None:
        return a
    return node(a, b)


def vertex_sum(tree, n):
    if not tree:
        return 0
    left, right = tree
    a, b = leaves(left), leaves(right)
    return (n - a - b) * comb(a, 2) * comb(b, 2) + vertex_sum(left, n) + vertex_sum(right, n)


def gain(n, a, b):
    return Fraction(a * b * (a - b)**2 * (7 * (a + b) - 6 * n), 21)


def grid_interval(m):
    """Uniform-mesh enclosure, using a table of integer numerators with denominator 16 m^5."""
    if m < 1:
        raise ValueError("the mesh size must be positive")
    best = [0] * (m + 1)
    for j in range(1, m + 1):
        best[j] = max(j * (6*m+j)**4, max(
            best[i]+16*j*(j-i)*(6*m+i)*(6*m+2*i-j)**2 for i in range(j)))
    lower = Fraction(1,7)+Fraction(10*best[m],16807*16*m**5)
    return lower, lower+Fraction(9720,16807*m)


def verify_bellman():
    """Check the uncompressed Bernstein inequalities on every ordered pair of cells."""
    source = (Path(__file__).parent / "BellmanData.lean").read_text()
    n = 1069
    denominator, value_scale = 2**28, 10**13

    def unpack(name, bits):
        match = re.search(rf"def {name} : ℕ → ℕ\n(.*?)  \| _ => 0", source, re.S)
        blocks = [int(word, 16) for word in re.findall(r"=> 0x([0-9a-f]+)", match.group(1))]
        return [(blocks[i // 64] >> (bits * (i % 64))) % (1 << bits) for i in range(n + 1)]

    knots, ordinates = unpack("xs", 32), unpack("ys", 56)
    assert knots[0] == 0 and knots[-1] == denominator
    assert all(a < b for a, b in zip(knots, knots[1:]))
    slopes = [Fraction(b-a, y-x) for a,b,x,y in zip(ordinates, ordinates[1:], knots, knots[1:])]
    assert all(a <= b for a,b in zip(slopes, slopes[1:]))
    power = denominator**5
    for i, z in enumerate(knots):
        assert 16 * ordinates[i] * power >= value_scale*z*(6*denominator+z)**4
        for j in range(i):
            w = knots[j]
            width = knots[j+1]-w
            v = 6*denominator+2*w-z
            p = (z-w)*(6*denominator+w)
            q = z-6*denominator-2*w
            a = (ordinates[i]-ordinates[j])*power-value_scale*z*p*v*v
            b = (ordinates[j]-ordinates[j+1])*power-value_scale*z*width*(q*v*v+4*p*v)
            c = -value_scale*z*width**2*(-v*v+4*q*v+4*p)
            d = -value_scale*z*width**3*(-4*v+4*q)
            e = 4*value_scale*z*width**4
            assert min(a,4*a+b,6*a+3*b+c,4*a+3*b+2*c+d,a+b+c+d+e) >= 0
    upper = Fraction(1,7)+Fraction(10*ordinates[-1],16807*value_scale)
    assert upper == Fraction(4153934759454101,16807000000000000)
    for m in (1, 2, 20, 100):
        lower, upper_grid = grid_interval(m)
        assert lower <= upper and upper_grid > Fraction(24715502760578219,10**17)
    print(f"Checked all {n*(n+1)//2} Bellman transitions. Exact upper bound: {upper}")


def main():
    tested = 0
    for n in range(5, 11):
        for tree in shapes(n):
            actual = sum(restriction(tree, s) == TARGET for s in combinations(range(n), 5))
            assert actual == vertex_sum(tree, n)
            tested += 1
    weights = (3032479, 6064966, 15878291, 43275605, 118217296, 322975827, 882401523,
               2410881241, 6587521620, 18004153379, 49242991783, 135076876291, 787285729699)
    n = remaining = sum(weights)
    assert n == 10**12
    density = Fraction(1, 7)
    for a in weights[:-1]:
        b = remaining - a
        density += 30 * gain(n, a, b) / n**5
        remaining = b
    expected = Fraction(10813032457752971140573836271220086621304720510453660906803,
                        43750000000000000000000000000000000000000000000000000000000)
    assert density == expected
    assert density > Fraction(24715502760578219, 10**17)
    print(f"Checked all sampled restrictions of {tested} tree shapes.")
    print(f"Exact limiting certificate: {density}")
    verify_bellman()


if __name__ == "__main__":
    main()
