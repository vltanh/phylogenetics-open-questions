"""Exact tests for the finite chromosome, its stopping equations and class paths."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial

RAW = list(product(range(2), repeat=10))
LUMPS = list(product(range(4), range(3), range(2)))
THIRD = Q(1, 3)
HALF = Q(1, 2)


def classify(s):
    equal = sum(s[i] == s[i + 1] for i in (0, 2, 4))
    a, b, c, j = s[-4:]
    root = 1 if a != b else 2 if a == c else 0
    return equal, root, j


def concordant(s):
    """Follow both paths through each internal map and then into the root."""
    a, b = 0, 1
    for i in range(0, 6, 2):
        a, b = s[i + a], s[i + b]
        if a == b:
            return True
    a, b, c = s[6 + a], s[6 + b], s[8]
    return bool(s[9]) if a == b == c else a == b


def good(lump):
    k, r, j = lump
    return k > 0 or r == 0 or (r == 2 and j == 1)


def flip(s, i):
    return s[:i] + (1 - s[i],) + s[i + 1:]


def replacement(s, i):
    if i < 9:
        return HALF
    return THIRD if s[i] == 0 else 2 * THIRD


def rates(s):
    moves = defaultdict(Q)
    for i in range(10):
        target = classify(flip(s, i))
        if target != classify(s):
            moves[target] += replacement(s, i)
    return moves


def lump_rates(lump):
    k, r, j = lump
    result = {(k, r, 1 - j): THIRD * (1 + j)}
    if k:
        result[k - 1, r, j] = Q(k)
    if k < 3:
        result[k + 1, r, j] = Q(3 - k)
    for i, a in enumerate((HALF, Q(1), HALF)):
        if i != r:
            result[k, i, j] = a
    return result


def evolve(t):
    """Apply each row kernel once, avoiding any reduction to lumped states."""
    h = {s: Q(concordant(s)) for s in RAW}
    for i in range(10):
        h = {s: h[s] + (1 - t) * replacement(s, i) * (h[flip(s, i)] - h[s])
             for s in RAW}
    for s in RAW:
        k, r, j = classify(s)
        survive = (1 - t**2)**k * (1 + t**2)**(3 - k) / 8
        root = (2 * THIRD + t**2 * (0, 1, 2 * THIRD)[r] - t**2 * 2 * THIRD
                + t * (1 + t**2 * (-1, -1, 3)[r]) * (THIRD - j) / 4)
        assert h[s] == 1 - survive * root
    return h


def solve(rows):
    """Gaussian elimination over the rationals."""
    for i, row in enumerate(rows):
        assert row[i]
        a = row[i]
        row[:] = [x / a for x in row]
        for j, other in enumerate(rows):
            if i != j:
                a = other[i]
                other[:] = [x - a * y for x, y in zip(other, row)]
    return dict(zip(LUMPS, (r[-1] for r in rows), strict=True))


def killed(z=None):
    """Compute the mean for z=None and the transform otherwise."""
    rows = []
    for i, s in enumerate(LUMPS):
        row = [Q(0)] * (len(LUMPS) + 1)
        if good(s):
            row[-1] = Q(z is None)
            row[i] = Q(0) if z is None else z
            for target, rate in lump_rates(s).items():
                row[i] += rate
                row[LUMPS.index(target)] -= rate
        else:
            row[i] = Q(1)
            row[-1] = Q(z is not None)
        rows.append(row)
    u = solve(rows)
    # Apply the raw refresh generator at every state.
    for s in RAW:
        a = u[classify(s)]
        if concordant(s):
            b = sum(replacement(s, i) * (a - u[classify(flip(s, i))]) for i in range(10))
            assert b + (z or 0) * a == int(z is None)
        else:
            assert a == int(z is not None)
    return u


def laws():
    mass = {s: THIRD * (2 - s[9]) / 2**9 for s in RAW}
    assert sum(mass.values()) == 1
    assert sum(mass[s] for s in RAW if concordant(s)) == Q(11, 12)
    slow = {s: p * 8 for s, p in mass.items()
            if s[0] == s[1] and s[2] != s[3] and s[4] != s[5]}
    neutral = {s: p * Q(12, 11) for s, p in mass.items() if concordant(s)}
    fast = {s: p * 2 for s, p in mass.items() if s[0] == s[1]}
    return slow, neutral, fast


def profile(t):
    return [1 - (1 - t**2) * (1 + t**2)**2,
            ((1 + t**2)**3 * (1 + t / 32 + 3 * t**2 / 8 + 3 * t**3 / 32) - 1) / 11,
            t**2]


def check_display(reaches):
    """Certify the rounded reach and crossing distances in the profile diagram."""
    for i, (distance, reach) in enumerate(((214, 3248), (1009, 3634), (1498, 3831))):
        assert abs(reaches[i] - Q(reach, 1000)) < Q(1, 2000)
        for sign in (-1, 1):
            d = Q(2 * distance + sign, 2000)
            # Alternating Taylor bounds for exp(-d), with d < 2.
            upper = sum((-d)**j / factorial(j) for j in range(21))
            lower = upper - d**21 / factorial(21)
            if i == 0:
                # On this bracket t^6 + t^4 - t^2 is increasing.
                assert lower > Q(4, 5)
            for t in (lower, upper):
                assert sign * (profile(t)[i] - Q(1, 20)) < 0


def check_reversal():
    for s in RAW:
        assert good(classify(s)) == concordant(s)
        assert rates(s) == lump_rates(classify(s))
    focal = laws()
    for law in focal:
        assert sum(law.values()) == 1
    for t in map(Q, [0, Q(1, 4), HALF, 2 * THIRD, 1]):
        h = evolve(t)
        gain = [12 * sum(p * h[s] for s, p in law.items()) - 11 for law in focal]
        assert gain == profile(t)
        if t == HALF:
            assert gain[0] < Q(1, 20) < gain[1]
        if t == Q(1, 4):
            assert gain[1] < Q(1, 20) < gain[2]
    u = killed()
    reaches = [sum(p * u[classify(s)] for s, p in law.items()) for law in focal]
    assert reaches == [Q(119337371, 36744504), Q(122399413, 33682462), Q(140771665, 36744504)]
    assert reaches[0] < reaches[1] < reaches[2]
    check_display(reaches)
    for z in [Q(0), HALF, Q(3)]:
        f = killed(z)
        for law in focal:
            value = sum(p * f[classify(s)]**2 for s, p in law.items())
            assert value == 1 if z == 0 else 0 < value < 1
    print("PASS parental maps, lumping, threshold profiles and stopping equations")


def class_step(n, t, child, parent):
    """Each child retains a carrier-compatible donor or draws a fresh one."""
    out = {}
    for i in range(n):
        donors = [a for a in range(n) if (i < child) == (a < parent)]
        assert donors
        out[i] = [t * (j in donors) / len(donors) + (1 - t) / n for j in range(n)]
        assert sum(out[i]) == 1
    return out


def table_step(n, t, child, parent):
    """Average over focal assignments and whole marker maps directly."""
    choices = [[a for a in range(n) if (i < child) == (a < parent)] for i in range(n)]
    centers = list(product(*choices))
    out = defaultdict(Q)
    for center in centers:
        for marker in product(range(n), repeat=n):
            prob = Q(1, len(centers))
            for a, b in zip(center, marker):
                prob *= t * (a == b) + (1 - t) / n
            out[marker] += prob
    assert sum(out.values()) == 1
    return out


def path_survival(n, t, path, maps):
    """Compare the stopped-pair recursion to the full parental maps."""
    mass = {(0, 1): Q(1)}
    for i, j in zip(path, path[1:]):
        rows = class_step(n, t, i, j)
        law = maps[i, j]
        nxt = defaultdict(Q)
        check = defaultdict(Q)
        for (a, b), p in mass.items():
            for x, y in product(range(n), repeat=2):
                if x != y:
                    nxt[x, y] += p * rows[a][x] * rows[b][y]
            for marker, prob in law.items():
                if marker[a] != marker[b]:
                    check[marker[a], marker[b]] += p * prob
        assert nxt == check
        mass = nxt
    return sum(mass.values())


def check_paths(n=3, w=Q(2), B=4):
    transitions = {}
    for k in range(n + 1):
        p = w * k / (n + (w - 1) * k)
        row = [comb(n, i) * p**i * (1 - p)**(n - i) for i in range(n + 1)]
        assert sum(row) == 1
        assert sum(i * x for i, x in enumerate(row)) == n * p
        assert sum(w**(-i) * x for i, x in enumerate(row)) <= w**(-k)
        assert sum(x * (n + 1) * p / (i + 1) for i, x in enumerate(row)) <= 1
        for i, x in enumerate(row):
            transitions[k, i] = x
    paths = {(1,): Q(1)}
    for _ in range(B):
        paths = {path + (i,): x * transitions[path[-1], i]
                 for path, x in paths.items() for i in range(n + 1)
                 if transitions[path[-1], i]}
    assert sum(paths.values()) == 1
    assert sum(p for path, p in paths.items() if path[-1] == 0) <= 1 / w
    fixed = {path[::-1]: x for path, x in paths.items() if path[-1] == n}
    success = sum(fixed.values())
    assert 0 < success < 1
    for t in [Q(0), THIRD, HALF, Q(1)]:
        maps = {(i, j): table_step(n, t, i, j)
                for j, i in transitions if transitions[j, i] and i > 0}
        residual = Q(0)
        for path, p in fixed.items():
            failure = path_survival(n, t, path, maps)
            assert 0 <= failure <= 1 - t**(2 * B)
            residual += p * failure
        gain = 1 - residual / (success * (1 - Q(1, n))**B)
        if t in (0, 1):
            assert gain == t
    print("PASS binomial trajectories, fixation weighting, class transitions and marker recursion")


if __name__ == "__main__":
    check_reversal()
    check_paths()
