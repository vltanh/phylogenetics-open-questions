"""Five triplet probabilities on finite directed neighbourhoods, with a truncation bound."""

from math import exp, expm1, fsum
from itertools import product
from fractions import Fraction


def mm(A, B):
    columns = tuple(zip(*B))
    return [[sum(x * y for x, y in zip(row, col)) for col in columns] for row in A]


def heat(R, elapsed, rate, tolerance=1e-13):
    """Uniformize in short intervals, returning a row-stochastic approximation and TV bound."""
    from math import ceil

    n = len(R)
    if not n or any(
        len(row) != n or min(row) < 0 or abs(sum(row) - 1) > 1e-12 for row in R
    ):
        raise ValueError("R must be a finite row-stochastic neighbour matrix")
    if elapsed < 0 or rate < 0 or not 0 < tolerance < 1:
        raise ValueError("invalid time, rate or tolerance")
    mu = elapsed * rate
    parts = max(1, ceil(mu / 8))
    step = mu / parts
    eye = [[int(i == j) for j in range(n)] for i in range(n)]
    P = eye
    term = exp(-step)
    cumulative = term
    acc = [[x * term for x in row] for row in P]
    k = 0
    while True:
        # Once k+2 exceeds the Poisson mean, the uncomputed tail is bounded
        # by a geometric series starting at the next Poisson probability.
        nxt = term * step / (k + 1)
        ratio = step / (k + 2)
        bound = nxt / (1 - ratio) if ratio < 1 else 1.0
        if bound <= tolerance / parts:
            break
        k += 1
        term = nxt
        P = mm(P, R)
        cumulative += term
        for i in range(n):
            for j in range(n):
                acc[i][j] += term * P[i][j]
    acc = [[v / cumulative for v in row] for row in acc]
    answer = eye
    power = parts
    while power:
        if power % 2:
            answer = mm(answer, acc)
        power //= 2
        if power:
            acc = mm(acc, acc)
    return answer, min(1.0, parts * bound)


def cells(H, D, J):
    return (1 - H - 2 * D + 2 * J, H - J, D - J, D - J, J)


def forward(initial, U, K, L=None):
    """U is the internal edge, K is either sister edge, and L the outgroup edge."""
    n = len(initial)
    if L is None:
        L = mm(U, K)
    # A composed marginal appears in D when supplied L is an approximate outgroup edge.
    Ls = mm(U, K)
    H = sum(
        initial[r] * U[r][h] * sum(x * x for x in K[h])
        for r in range(n)
        for h in range(n)
    )
    D = sum(initial[r] * sum(x * y for x, y in zip(L[r], Ls[r])) for r in range(n))
    J = sum(
        initial[r] * U[r][h] * sum(x * y * y for x, y in zip(L[r], K[h]))
        for r in range(n)
        for h in range(n)
    )
    return cells(H, D, J)


def directed(R, initial, root_age, sister_age, rate=1.0, tolerance=1e-12):
    if len(initial) != len(R) or min(initial) < 0 or abs(sum(initial) - 1) > 1e-12:
        raise ValueError("invalid root law")
    if not 0 <= sister_age <= root_age:
        raise ValueError("invalid split ages")
    L, d = heat(R, root_age, rate, tolerance / 4)
    U, g = heat(R, root_age - sister_age, rate, tolerance / 4)
    K, h = heat(R, sister_age, rate, tolerance / 4)
    return forward(initial, U, K, L), min(1.0, d + g + 2 * h)


def coordinate(m, k, T, t):
    if not isinstance(m, int) or m < 2 or k <= 0 or not 0 <= t <= T:
        raise ValueError("invalid coordinate")
    u = 1 / m
    a, b = exp(-k * T), exp(-k * t)
    H = u + (1 - u) * b * b
    D = u + (1 - u) * a * a
    J = u * H + (D - u) * (2 * u + (1 - 2 * u) * b)
    return (H, D, J)


def hamming(parameters, T, t):
    from math import prod

    rows = [coordinate(m, k, T, t) for m, k in parameters]
    if not rows:
        raise ValueError("at least one coordinate is required")
    return cells(*(prod(z) for z in zip(*rows)))


def moment_atoms(factors):
    """Distribution of subset-product fidelities for rational one-step factors."""
    atom = {Fraction(1): Fraction(1)}
    for m, fidelity in factors:
        if m < 2 or not 0 < fidelity < 1:
            raise ValueError("invalid factor")
        from collections import defaultdict

        nxt = defaultdict(Fraction)
        for x, w in atom.items():
            nxt[x] += w / m
            nxt[x * fidelity] += w * (m - 1) / m
        atom = dict(nxt)
    return atom


def annihilator(moments):
    """Recover monic annihilating polynomial at the first singular Hankel matrix."""
    for r in range(1, (len(moments) - 1) // 2 + 1):
        # Invert the leading order-r Hankel block for the monic candidate.
        tab = [list(moments[i : i + r]) + [-moments[i + r]] for i in range(r)]
        for j in range(r):
            pivot = next((i for i in range(j, r) if tab[i][j]), None)
            if pivot is None:
                raise ValueError("singular leading block before a valid termination")
            tab[j], tab[pivot] = tab[pivot], tab[j]
            y = tab[j][j]
            tab[j] = [v / y for v in tab[j]]
            for i in range(r):
                if i != j:
                    h = tab[i][j]
                    tab[i] = [x - h * y for x, y in zip(tab[i], tab[j])]
        poly = [row[-1] for row in tab] + [1]
        residual = sum(
            poly[i] * poly[j] * moments[i + j]
            for i in range(r + 1)
            for j in range(r + 1)
        )
        if residual == 0:
            return poly
    return None
