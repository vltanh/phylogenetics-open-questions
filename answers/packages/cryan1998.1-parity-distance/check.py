"""Exact finite checks for the parity law and the distance to ternary mixtures."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product

CUBE = tuple(product((0, 1), repeat=3))


def law(rho):
    return tuple((1 + (-1) ** sum(s) * rho) / 8 for s in CUBE)


def mass_error(p, q):
    return sum(abs(a - b) for a, b in zip(p, q, strict=True))


def closest(r):
    """Choose r so rho is rational and the square root is 1+2r."""
    rho = 4 * r * (1 + r)
    assert 0 <= rho <= 1
    p = law(rho)
    q = list(p)
    q[0] -= r
    q[1] += r / 2
    q[2] += r / 2
    assert q[0] * q[3] == q[1] * q[2]
    assert min(q) >= 0 and sum(q) == 1
    assert mass_error(p, q) == 2 * r
    for i, (x, y, z) in enumerate(CUBE):
        a = [1 - 2 * r, 1 + 2 * r]
        first = int(x == 0) * a[y] * a[z] / 8
        second = p[i] if x == 1 and y == 0 else 0
        third = p[i] if x == 1 and y == 1 else 0
        assert first + second + third == q[i]
    return p, q


def test_blocks():
    # Each block has a balanced Boolean projection with unequal atom masses.
    mu = (F(1, 6), F(1, 3), F(1, 2))
    for r in [F(0), F(1, 12), F(1, 8), F(1, 5)]:
        p, q = closest(r)
        lifted = []
        for table in (p, q):
            actual, proj = [], [0] * 8
            for a, b, c in product(range(3), repeat=3):
                s = (a == 2, b == 2, c == 2)
                idx = CUBE.index(s)
                mass = 8 * mu[a] * mu[b] * mu[c] * table[idx]
                proj[idx] += mass
                actual.append(mass)
            assert tuple(proj) == tuple(table)
            lifted.append(actual)
        assert mass_error(*lifted) == 2 * r


def test_faces():
    # Work with integer numerators for product components on a quarter grid.
    terms = [
        tuple(
            (a if x else 4 - a) * (b if y else 4 - b) * (c if z else 4 - c)
            for x, y, z in CUBE
        )
        for a, b, c in product(range(5), repeat=3)
    ]
    odd = (1, 2, 4, 7)
    faces = [
        (i, j, s, i ^ j ^ s)
        for i, j in combinations_with_replacement(odd, 2)
        if i != j
        for s in range(8)
        if (i ^ s).bit_count() == (j ^ s).bit_count() == 1
    ]
    for x, y, z in combinations_with_replacement(terms, 3):
        q = [a + 2 * b + 3 * c for a, b, c in zip(x, y, z)]
        assert any(q[i] * q[j] >= q[s] * q[t] for i, j, s, t in faces)
        # At rho=1 the target has weight one quarter on even-parity triples.
        total = 6 * 64
        d = sum(abs(m - (0 if i in odd else total // 4)) for i, m in enumerate(q))
        assert d * d + 2 * total * d >= total * total


def test_chain():
    for n in range(1, 7):
        for mask in product((0, 1), repeat=n):
            for bits in product((0, 1), repeat=n):
                state = (0, 0)
                emitted = []
                for marked, fresh in zip(mask, bits):
                    state = (fresh, state[1] ^ (marked & fresh))
                    emitted.append(state[0])
                assert tuple(emitted) == bits
                assert state[1] == sum(a * b for a, b in zip(mask, bits)) % 2
    for label in (0, 1):
        for flips in range(5):
            p = [flips, flips]
            p[label] = 10 - flips
            for q in product(range(12), repeat=2):
                wrong = int(q[1] > q[0]) != label
                assert (10 - 2 * flips) * wrong <= mass_error(p, q)


if __name__ == "__main__":
    test_chain()
    test_faces()
    test_blocks()
    print("Parity transitions, evaluator, cube faces and lifted distances pass.")
