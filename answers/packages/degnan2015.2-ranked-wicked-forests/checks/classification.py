"""Check the complete labelled five-taxon classification in exact arithmetic."""

from fractions import Fraction as F
from functools import cache
from itertools import permutations, product
from math import comb, prod

from verify import LEFT, RIGHT, WITNESS, add, evaluate, polynomial, rankings


def rename(tree, permutation):
    return tuple(
        sum(1 << j for i, j in enumerate(permutation) if mask & (1 << i))
        for mask in tree
    )


@cache
def bernstein_positive(terms):
    """Test on the closed unit cube by exact Bernstein coefficients."""
    degrees = (1, 3, 6)
    assert all(
        all(i <= d for i, d in zip(powers, degrees, strict=True)) for powers, _ in terms
    )
    for point in product(*(range(d + 1) for d in degrees)):
        total = sum(
            coeff
            * prod(
                F(comb(i, a), comb(d, a))
                for i, a, d in zip(point, powers, degrees, strict=True)
            )
            for powers, coeff in terms
            if all(a <= i for a, i in zip(powers, point, strict=True))
        )
        if total < 0:
            return False
    return True


def check_all():
    trees = rankings(5)
    orbit = {(rename(LEFT, p), rename(RIGHT, p)) for p in permutations(range(5))}
    assert len(orbit) == 30
    assert {s for s, _ in orbit} == {t for _, t in orbit}
    assert len({s for s, _ in orbit}) == len(orbit)
    direct = polynomial(LEFT, LEFT, 5)
    cross = polynomial(LEFT, RIGHT, 5)
    candidates = set()
    for s in trees:
        law = {t: polynomial(s, t, 5) for t in trees}
        total = {}
        for t, q in law.items():
            total = add(total, q)
            if (s, t) in orbit:
                assert law[s] == direct and q == cross
                assert evaluate(q, WITNESS) > evaluate(law[s], WITNESS)
            if s != t and not bernstein_positive(
                tuple(sorted(add(law[s], q, -1).items()))
            ):
                candidates.add((s, t))
        assert total == {(0, 0, 0): F(1)}
    assert {(s, t) for s, t in candidates if (t, s) in candidates} == orbit
    print("Every labelled pair agrees with the classification up to permutation.")


def check_projection():
    q = add(polynomial(LEFT, RIGHT, 5), polynomial(LEFT, LEFT, 5), -1)
    for i in range(1, 100):
        z = F(i, 100)
        d = (z - 1) ** 2 * (2 * z**2 + 2 * z - 3) / 36
        assert evaluate(q, (F(1), F(1), z)) == d
        if d > 0:
            t = 1 - d / 4
            assert 0 < t < 1 and evaluate(q, (t, t, z)) > 0
        for j in range(1, 10):
            y = F(j, 10)
            a = (
                y**2 * (10 * z**4 + 25 * z**2 + 10 * z - 45)
                - 50 * y * z**2
                - 30 * z
                + 90
            )
            b = 180 - 120 * z + y * (10 * z**3 + 60 * z - 120)
            assert 0 < a <= 90
            assert evaluate(q, (b / a, y, z)) == 0
            if d <= 0:
                assert b >= a
    print("Exact threshold and positive interval construction passed.")


if __name__ == "__main__":
    check_all()
    check_projection()
