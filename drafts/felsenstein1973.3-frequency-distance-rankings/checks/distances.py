"""Exact topology comparisons in a dated, neutral, biallelic drift triplet."""

from fractions import Fraction as F
from itertools import product
from math import comb
from functools import cmp_to_key


def transition(copies):
    if not isinstance(copies, int) or copies < 2:
        raise ValueError("at least two gene copies are required")
    return [
        [
            F(comb(copies, j) * i**j * (copies - i) ** (copies - j), copies**copies)
            for j in range(copies + 1)
        ]
        for i in range(copies + 1)
    ]


def mm(A, B):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*B)] for row in A]


def power(A, k):
    if not isinstance(k, int) or k < 0:
        raise ValueError("integer nonnegative time required")
    n = len(A)
    ans = [[F(i == j) for j in range(n)] for i in range(n)]
    while k:
        if k % 2:
            ans = mm(ans, A)
        k //= 2
        if k:
            A = mm(A, A)
    return ans


def distribution(copies, root, T, t):
    if not isinstance(root, int) or not 0 <= root <= copies or not 0 < t < T:
        raise ValueError("invalid root or ages")
    K = transition(copies)
    stem = power(K, T - t)[root]
    tips = power(K, t)
    p = [sum(v * row[i] for v, row in zip(stem, tips)) for i in range(copies + 1)]
    pair = [
        [
            sum(v * row[i] * row[j] for v, row in zip(stem, tips))
            for j in range(copies + 1)
        ]
        for i in range(copies + 1)
    ]
    return p, pair


def compare(x, y):
    return int(x > y) - int(x < y)


def radical_sign(A, B, z):
    """Sign(sqrt(A)-sqrt(B)-z), using integer comparisons only."""
    if z < 0:
        return -radical_sign(B, A, -z)
    delta = A - B - z * z
    if delta < 0:
        return -1
    return compare(delta * delta, 4 * z * z * B)


def chord_score(N, i, j):
    a = i * j
    b = (N - i) * (N - j)
    # Maximizing (sqrt(a)+sqrt(b))^2 preserves all chord-distance ties.
    return (a + b, 4 * a * b)


def chord_cmp(x, y):
    return radical_sign(x[1], y[1], y[0] - x[0])


def kur_score(N, i, j):
    # Negative of the distance up to a common positive constant.
    def term(num, den):
        return F(num, den) if den else F(0)

    return -term((i - j) ** 2, i + j) - term((i - j) ** 2, 2 * N - i - j)


def winners(values, cmp):
    best = max(values, key=cmp_to_key(cmp))
    return tuple(i for i, v in enumerate(values) if cmp(v, best) == 0)


def orientations(observation):
    x, y, z = observation
    return ((x, y, z), (y, x, z), (z, x, y))


def summarize(N, root, T, t):
    p, s = distribution(N, root, T, t)
    sums = [[F(0), F(0)] for _ in range(4)]
    disagreement = []
    for data in product(range(N + 1), repeat=3):
        ori = orientations(data)
        L = [p[x] * s[y][z] for x, y, z in ori]
        if not sum(L):
            continue
        oracle = winners(L, compare)
        cw = winners([chord_score(N, y, z) for x, y, z in ori], chord_cmp)
        kw = winners([kur_score(N, y, z) for x, y, z in ori], compare)
        if list(data) == sorted(data) and cw != kw:
            disagreement.append((data, cw, kw))
        metrics = [
            F(0) if y == z else 1 + 1 / (1 + s[y][z] / (p[y] * p[z])) for x, y, z in ori
        ]
        mw = winners([-q for q in metrics], compare)
        assert mw == oracle if len(set(data)) == 3 else mw == cw == kw
        for row, W in zip(sums, [cw, kw, oracle, mw]):
            row[0] += sum(L[i] for i in W) / (3 * len(W))
            row[1] += sum(L) * F(len(set(W) & set(oracle)), 3 * len(W))
    return sums, disagreement


if __name__ == "__main__":
    for root in (1, 2, 3):
        vals, d = summarize(6, root, 2, 1)
        print(
            "root",
            root,
            "success, ML-set agreement",
            [[round(float(x), 8) for x in row] for row in vals],
        )
        print("differences", *[str(vals[0][j] - vals[1][j]) for j in [0, 1]])
        print("strict disagreement data", d)
    p, s = distribution(6, 3, 2, 1)
    L = [p[x] * s[y][z] for x, y, z in orientations((1, 2, 2))]
    print("mixed-to-identical sister likelihood ratio", L[1] / L[0])


def profile_agreement_gap(copies, root, T, t, max_age):
    """Expected S-minus-K agreement with exact ML profiling the ancestral count and all integer ages through max_age."""
    from itertools import combinations

    if T > max_age:
        raise ValueError("the evaluated experiment must belong to the search family")
    models = []
    # Precompute each kernel only once; store just the marginal and pair tables.
    K = transition(copies)
    P = [power(K, i) for i in range(max_age + 1)]
    for A in range(2, max_age + 1):
        for g in range(1, A):
            U = P[A - g]
            L = P[A]
            B = P[g]
            for r in range(copies + 1):
                pair = [
                    [
                        sum(U[r][h] * B[h][i] * B[h][j] for h in range(copies + 1))
                        for j in range(copies + 1)
                    ]
                    for i in range(copies + 1)
                ]
                models.append((L[r], pair))
    true = distribution(copies, root, T, t)
    total = F(0)
    for obs in combinations(range(copies + 1), 3):
        ori = orientations(obs)
        cw = winners([chord_score(copies, y, z) for x, y, z in ori], chord_cmp)
        kw = winners([kur_score(copies, y, z) for x, y, z in ori], compare)
        if cw == kw:
            continue
        likelihoods = [max(p[x] * S[y][z] for p, S in models) for x, y, z in ori]
        ml = winners(likelihoods, compare)
        diff = F(len(set(cw) & set(ml)), len(cw)) - F(len(set(kw) & set(ml)), len(kw))
        total += 2 * diff * sum(true[0][x] * true[1][y][z] for x, y, z in ori)
    return total
