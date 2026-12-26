"""Independent rational checks for the merger and mutation transforms."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, prod

from spectrum import agreement, binary, event_pgf, observed


def unique(n, theta, p):
    """Race the next merger against arrival at a previously unmarked site."""
    @cache
    def go(k, remaining):
        if k == 1:
            return F(1)
        merge = (k - 1) * go(k - 1, remaining)
        hit = theta * sum(p[j] * go(k, remaining - {j}) for j in remaining)
        return (merge + hit) / (k - 1 + theta)

    return go(n, frozenset(range(len(p))))


def character(mask, theta, p, z):
    """Integrate the sign of a parity test over independently timed epochs."""
    @cache
    def transform(state):
        k = len(state)
        if k == 1:
            return F(1)
        cost = F(0)
        for size, bits in state:
            parity = sum((-1 if bits >> j & 1 else 1) * w for j, w in enumerate(p))
            cost += theta / 2 * (1 - z[size - 1] * parity)
        numerator = F(0)
        for i, j in combinations(range(k), 2):
            merged = (state[i][0] + state[j][0], state[i][1] ^ state[j][1])
            other = [s for h, s in enumerate(state) if h not in (i, j)]
            numerator += transform(tuple(sorted(other + [merged])))
        return numerator / (comb(k, 2) + cost)

    return transform(tuple((1, m) for m in mask))


def sign(x, mask):
    return (-1) ** sum((a & b).bit_count() for a, b in zip(x, mask, strict=True))


def check():
    for n in range(2, 9):
        for theta in map(F, [0, F(1, 5), 1, F(9, 2)]):
            for p in [(F(1),), (F(1, 3), F(2, 3)), (F(1, 4), F(0), F(1, 4), F(1, 2))]:
                assert unique(n, theta, p) == agreement(n, theta, p)
            for z in map(F, [0, F(1, 3), 1]):
                total = prod(k / (k + theta * (1 - z)) for k in range(1, n))
                assert event_pgf(n, theta, [z] * (n - 1)) == total

    for n, p in [(2, (F(1),)), (3, (F(1, 3), F(2, 3))), (5, (F(1),))]:
        for theta in map(F, [0, 1, F(7, 4)]):
            for z in [(F(1),) * (n - 1), tuple(F(i, n) for i in range(n - 1))]:
                law = binary(n, theta, p, z)
                assert min(law.values()) >= 0
                assert sum(law.values()) == event_pgf(n, theta, z)
                for mask in law:
                    value = sum(v * sign(x, mask) for x, v in law.items())
                    assert value == character(mask, theta, p, z)

    p = (F(1, 3), F(2, 3))
    assert agreement(3, 1, p) == F(335, 486)
    assert sum(v for x, v in binary(3, 1, p).items() if sum(observed(x, 2)) == 2) == F(26, 175)
    assert binary(2, 1, [1]) == {
        (0, 0): F(7, 12), (1, 1): F(1, 12), (0, 1): F(1, 6), (1, 0): F(1, 6)
    }
    assert agreement(2, 1, [1]) == F(3, 4)
    print("Agreement, marginal transforms and all binary parity tests passed.")


if __name__ == "__main__":
    check()
