"""Independent transition-kernel, conditional-size and sequential-boundary checks."""

from fractions import Fraction as F
from itertools import product
from math import comb, log, prod, isclose
from triplet import (
    cells,
    predictive,
    retains,
    conditional_p,
    invert,
    cad_query,
    topology_possible,
)


def direct(s, a, b):
    # Fix root state 0. Along root-to-sister ancestor the fidelity is a/b.
    def K(i, j, w):
        return F(1, s) + (int(i == j) - F(1, s)) * w

    p = [F(0)] * 5
    for i, j, k in product(range(s), repeat=3):
        z = K(0, i, a) * sum(K(0, h, a / b) * K(h, j, b) * K(h, k, b) for h in range(s))
        c = 4 if i == j == k else 1 if j == k else 2 if i == k else 3 if i == j else 0
        p[c] += z
    return tuple(p)


def geometry():
    for s, a, b in product(range(2, 8), (F(1, 5), F(2, 5)), (F(3, 5), F(4, 5))):
        p = cells(F(1, s), a, b)
        assert p == direct(s, a, b)
        states, rate, tau = invert(float(p[1] + p[4]), float(p[2] + p[4]), float(p[4]))
        assert isclose(states, s, rel_tol=1e-9)
        assert isclose(rate, -(1 - 1 / s) * log(a), rel_tol=1e-9)
        assert isclose(tau, log(b) / log(a), rel_tol=1e-9)
    print(
        "24 exact comparisons to a state-labelled Markov kernel and full parameter inverses"
    )


def conditional():
    for n in range(25):
        for alpha in [F(1, 3), F(1, 5), F(1, 20)]:
            mass = sum(
                F(comb(n, k), 2**n)
                for k in range(n + 1)
                if conditional_p((0, 0, k, n - k, 0), 0) <= alpha
            )
            assert mass <= alpha
    print("75 exact conditional type-I checks, including the empty discordant pool")


def crossing():
    N = 11
    for s in (2, 3, 6):
        p = cells(F(1, s), F(1, 4), F(3, 4))
        alpha = F(1, 4)
        start = (0,) * 5
        live = {start: (F(1), F(1), F(1))}
        reject = F(0)
        for step in range(1, N + 1):
            nxt = {}
            for c, (mass, l, q) in live.items():
                for i, pi in enumerate(p):
                    if not pi:
                        continue
                    new = tuple(x + (i == j) for j, x in enumerate(c))
                    l2 = l * pi
                    q2 = q * F(c[i] + 1, step + 4)
                    x = mass * pi
                    if l2 <= alpha * q2:
                        reject += x
                    else:
                        prev = nxt.get(new, (F(0), l2, q2))
                        assert prev[1:] == (l2, q2)
                        nxt[new] = (prev[0] + x, l2, q2)
            live = nxt
        assert reject <= alpha and reject + sum(x[0] for x in live.values()) == 1
        print(
            "first-crossing probability by 11 sites at alpha=1/4, s =",
            s,
            ":",
            float(reject),
        )


def example():
    s, a, b = 4, F(1, 2), F(3, 4)
    p = cells(F(1, s), a, b)
    n = 1024
    counts = tuple(int(n * x) for x in p)
    assert sum(counts) == n
    for out in range(3):
        print(
            "outgroup",
            out,
            "conditional p",
            float(conditional_p(counts, out)),
            "candidate retained",
            retains(counts, s, a, b, out),
        )
    assert retains(counts, s, a, b, 0) and all(
        not retains(counts, s, a, b, o) for o in [1, 2]
    )
    assert conditional_p(counts, 0) == 1 and conditional_p(counts, 1) < F(1, 1000)
    assert [topology_possible(counts, o) for o in range(3)] == [True, False, False]
    assert "Exists" in cad_query(counts, 0)
    print("worked counts", counts)


def interior_membership():
    counts = (0, 0, 0, 0, 1)
    for a, b in [(F(0), F(1, 2)), (F(1, 2), F(1, 2)), (F(1, 2), F(1)), (F(1), F(1))]:
        assert not retains(counts, 4, a, b, 0)
    assert retains(counts, 4, F(1, 2), F(3, 4), 0)


if __name__ == "__main__":
    geometry()
    conditional()
    crossing()
    example()
    interior_membership()
