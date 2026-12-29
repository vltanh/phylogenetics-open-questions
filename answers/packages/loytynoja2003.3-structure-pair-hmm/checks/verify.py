"""Compare exact structured dynamic programming with all latent alignment paths."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product

MOVES = ((1, 1), (1, 0), (0, 1))
A = ((Q(1, 2), Q(1, 6), Q(1, 6)),
     (Q(1, 3), Q(1, 2), Q(0)),
     (Q(1, 4), Q(0), Q(1, 2)))
STOP = tuple(1 - sum(row) for row in A)
START = (Q(1, 2), Q(1, 4), Q(1, 4))
PI = ((Q(4, 5), Q(1, 5)), (Q(1, 3), Q(2, 3)), (Q(3, 8), Q(5, 8)))
W = (Q(1, 2), Q(1, 3), Q(1, 6))
CLASSES = range(len(PI))
RATES = (Q(0), Q(1, 2), Q(1))


def transition(pi, keep, a, x):
    return keep * (a == x) + (1 - keep) * pi[x]


def match(c, x, y):
    pi = PI[c]
    return sum(pi[a] * transition(pi, RATES[c], a, x)
               * transition(pi, (1 + RATES[c]) / 2, a, y) for a in range(2))


def emission(e, c, x, y, i, j):
    if e == 0:
        return match(c, x[i - 1], y[j - 1])
    return PI[c][x[i - 1] if e == 1 else y[j - 1]]


def dynamic(x, y, rho):
    best = {}
    forward = {}
    backward = {}
    m, n = len(x), len(y)

    def get(table, i, j, e, c):
        return table.get((i, j, e, c), Q(0))

    for i, j in product(range(m + 1), range(n + 1)):
        for f, (di, dj) in enumerate(MOVES):
            a, b = i - di, j - dj
            if min(a, b) < 0:
                continue
            v = [sum(get(forward, a, b, e, c) * A[e][f] for e in range(3)) for c in CLASSES]
            u = [max(get(best, a, b, e, c) * A[e][f] for e in range(3)) for c in CLASSES]
            total, largest = sum(v), max(u)
            for d in CLASSES:
                initial = START[f] * W[d] if a == b == 0 else Q(0)
                bfd = emission(f, d, x, y, i, j)
                forward[i, j, f, d] = bfd * (initial + (1 - rho) * v[d] + rho * W[d] * total)
                best[i, j, f, d] = bfd * max(initial, (1 - rho + rho * W[d]) * u[d],
                                            rho * W[d] * largest)

    for i, j in product(range(m, -1, -1), range(n, -1, -1)):
        next_weights = {}
        for f, (di, dj) in enumerate(MOVES):
            a, b = i + di, j + dj
            if a > m or b > n:
                continue
            u = [emission(f, d, x, y, a, b) * get(backward, a, b, f, d) for d in CLASSES]
            reset = rho * sum(w * mass for w, mass in zip(W, u))
            next_weights[f] = [(1 - rho) * mass + reset for mass in u]
        for e, c in product(range(3), CLASSES):
            backward[i, j, e, c] = (STOP[e] if (i, j) == (m, n) else Q(0)) + sum(
                A[e][f] * row[c] for f, row in next_weights.items()
            )

    return (sum(STOP[e] * get(forward, m, n, e, c) for e, c in product(range(3), CLASSES)),
            max(STOP[e] * get(best, m, n, e, c) for e, c in product(range(3), CLASSES)),
            {state: f * backward[state] for state, f in forward.items()})


def enumerate_paths(x, y, rho):
    mass, vmax = Q(0), Q(0)
    visiting = defaultdict(Q)
    def search(i, j, e, c, weight, history):
        nonlocal mass, vmax
        if (i, j) == (len(x), len(y)):
            if not history:
                return
            p = weight * STOP[e]
            mass += p
            vmax = max(vmax, p)
            for state in history:
                visiting[state] += p
            return
        for f, (di, dj) in enumerate(MOVES):
            a, b = i + di, j + dj
            if a > len(x) or b > len(y):
                continue
            for d in CLASSES:
                jump = START[f] * W[d] if not history else (
                    A[e][f] * ((1 - rho) * (c == d) + rho * W[d])
                )
                if jump:
                    state = a, b, f, d
                    search(*state, weight * jump * emission(f, d, x, y, a, b),
                           history + (state,))
    search(0, 0, 0, 0, Q(1), ())
    return mass, vmax, visiting


def run():
    for c in CLASSES:
        assert sum(match(c, x, y) for x, y in product(range(2), repeat=2)) == 1
        for x in range(2):
            assert sum(match(c, x, y) for y in range(2)) == PI[c][x]
            assert sum(match(c, y, x) for y in range(2)) == PI[c][x]
    count, posteriors = 0, 0
    for m, n in product(range(4), repeat=2):
        if m + n > 5:
            continue
        for values in product(range(2), repeat=m + n):
            for rho in (Q(0), Q(2, 5), Q(1)):
                args = values[:m], values[m:], rho
                likelihood, score, visit = dynamic(*args)
                reference, reference_score, reference_visit = enumerate_paths(*args)
                assert (likelihood, score) == (reference, reference_score), args
                assert all(visit.get(k, 0) == reference_visit.get(k, 0)
                           for k in visit.keys() | reference_visit.keys()), args
                count += 1
                posteriors += len(visit)
    print(f"{count} exact path likelihood/maximum comparisons and {posteriors} visit-mass checks")


if __name__ == "__main__":
    run()
