"""Check orbit counts and synthetic dinucleotide model identities."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, log, log2, pi

STATES = tuple("".join(x) for x in product("ACGT", repeat=2))
INDEX = {word: i for i, word in enumerate(STATES)}
N = len(STATES)


def complement(word):
    return word.translate(str.maketrans("ACGT", "TGCA"))


def reverse_complement(word):
    return complement(word)[::-1]


RC = tuple(INDEX[reverse_complement(word)] for word in STATES)


def distance(a, b):
    return sum(x != y for x, y in zip(STATES[a], STATES[b]))


def identifier(a, b, symmetric, strand):
    pairs = [(a, b)]
    if symmetric:
        pairs.append((b, a))
    if strand:
        pairs.extend((RC[i], RC[j]) for i, j in tuple(pairs))
    return min(pairs)


def orbit_count(symmetric, strand, d):
    return len({identifier(i, j, symmetric, strand)
                for i, j in product(range(N), repeat=2) if distance(i, j) == d})


def construct_generator(frequencies, symmetric, strand, double, seed):
    matrix = [[0 for _ in range(N)] for _ in range(N)]
    for i in range(N):
        for j in range(N):
            if i == j or (not double and distance(i, j) == 2):
                continue
            a, b = identifier(i, j, symmetric, strand)
            rate = Q(1 + (13 * a + 7 * b + 11 * seed) % 29, 90)
            matrix[i][j] = rate * frequencies[j] if symmetric else rate
        matrix[i][i] = -sum(matrix[i])
    return matrix


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def diag(entries):
    return [[x if i == j else 0 for j in range(len(entries))] for i, x in enumerate(entries)]


def transpose(a):
    return [list(column) for column in zip(*a)]


def add(a, b):
    return [[x + y for x, y in zip(row, other)] for row, other in zip(a, b)]


def scale(a, t):
    return [[t * x for x in row] for row in a]


def minus(a, b):
    return add(a, scale(b, -1))


def mul(a, b):
    cols = transpose(b)
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def norm(a):
    return max(sum(abs(x) for x in row) for row in a)


def tracesum(a):
    return sum(a[i][i] for i in range(len(a)))


def almost(a, b, bound=2e-10):
    assert norm(minus(a, b)) < bound, norm(minus(a, b))


def expm(a):
    """Floating reference using Taylor expansion after scaling."""
    n = len(a)
    m = norm(a)
    k = max(0, ceil(log2(m))) if m else 0
    reduced = scale(a, 2.0**(-k))
    term = result = eye(n)
    for degree in range(1, 26):
        term = scale(mul(term, reduced), 1 / degree)
        result = add(result, term)
    for _ in range(k):
        result = mul(result, result)
    return result


def logm_small(a):
    n = len(a)
    increment = minus(a, eye(n))
    assert norm(increment) < 0.65
    term = increment
    result = scale(term, 0)
    for degree in range(1, 70):
        result = add(result, scale(term, (-1)**(degree + 1) / degree))
        term = mul(term, increment)
    return result


def solve(a, b):
    n = len(a)
    width = len(b[0])
    rows = [list(row) + list(other) for row, other in zip(a, b)]
    determinant = 1.0
    for i in range(n):
        pivot = max(range(i, n), key=lambda j: abs(rows[j][i]))
        assert abs(rows[pivot][i]) > 1e-65
        if pivot != i:
            rows[i], rows[pivot] = rows[pivot], rows[i]
            determinant *= -1
        value = rows[i][i]
        determinant *= value
        rows[i] = [x / value for x in rows[i]]
        for j in range(n):
            if j != i:
                factor = rows[j][i]
                rows[j] = [x - factor * y for x, y in zip(rows[j], rows[i])]
    return [r[-width:] for r in rows], determinant


def verify_rates():
    frequency = [Q(1 + min(i, RC[i]), 1) for i in range(N)]
    frequency = [x / sum(frequency) for x in frequency]
    counts = []
    generators = 0
    for symmetric, strand in ((True, False), (True, True), (False, True)):
        counts.append(tuple(orbit_count(symmetric, strand, d) for d in (1, 2)))
        for double, seed in product((False, True), range(4)):
            q = construct_generator(frequency, symmetric, strand, double, seed)
            assert all(sum(row) == 0 for row in q)
            for i, j in combinations(range(N), 2):
                if symmetric:
                    assert q[i][j] * frequency[i] == q[j][i] * frequency[j]
                if strand:
                    assert q[i][j] == q[RC[i]][RC[j]] and q[j][i] == q[RC[j]][RC[i]]
                if distance(i, j) == 2:
                    assert (q[i][j] > 0) == double
            generators += 1
    assert counts == [(48, 72), (24, 42), (48, 78)]
    return generators


def verify_pair_ratios():
    root_frequency = [Q(i + 1, N * (N + 1) // 2) for i in range(N)]
    checks = 0
    for seed, double in product(range(4), (False, True)):
        q = construct_generator(root_frequency, False, True, double, seed)
        root_to_middle = expm(scale(q, 0.14))
        c = expm(scale(q, 0.07))
        a = expm(scale(q, 0.043))
        middle = mul(mul(transpose(c), diag(root_frequency)), root_to_middle)
        j_ca = mul(middle, a)
        for b_time in (0.031, 0.051, 0.059, 0.071):
            b = expm(scale(q, b_time))
            j_cb = mul(middle, b)
            ratio, _ = solve(j_ca, j_cb)
            almost(ratio, expm(scale(q, b_time - 0.043)))
            _, determinant = solve(ratio, eye(N))
            lag = -log(determinant)
            assert abs(lag + (b_time - 0.043) * tracesum(q)) < 2e-10
            estimate = scale(logm_small(ratio), 1 / lag)
            almost(estimate, scale(q, -1 / tracesum(q)))
            checks += 1
    return checks


def verify_conditioning():
    alphabet = "ACGT"
    x_space = tuple(product(alphabet, repeat=2))
    root_frequency = [Q(1, N)] * N
    q = construct_generator(root_frequency, False, True, True, 4)
    j = mul(mul(transpose(expm(scale(q, 0.11))), diag(root_frequency)),
            expm(scale(q, 0.32)))
    f = [[j[INDEX[x[0] + y[0]]][INDEX[x[1] + y[1]]] for y in x_space] for x in x_space]
    raw_first = [sum(row) for row in f]
    observed_first = [sum(column) for column in transpose(f)]
    reverse_column = [x_space.index(tuple(complement("".join(x)))) for x in x_space]
    conditional = [[x / raw_first[i] for x in row] for i, row in enumerate(f)]
    reconstructed = [[observed_first[reverse_column[i]] * x for x in row]
                     for i, row in enumerate(conditional)]
    almost(reconstructed, f)
    return N * N


def permutation(mapping):
    return [[int(mapping[i] == j) for j in range(N)] for i in range(N)]


def verify_alias():
    orbit = tuple(INDEX[x] for x in ("AA", "AC", "TT", "GT"))
    outside = set(range(N)) - set(orbit)
    successor = dict(zip(orbit, orbit[1:] + orbit[:1]))
    c = permutation([successor.get(i, i) for i in range(N)])
    inverse = transpose(c)
    c2 = mul(c, c)
    assert mul(c2, c2) == eye(N)
    background = [[int((i in outside) != (j in outside)) for j in range(N)] for i in range(N)]
    for i in range(N):
        background[i][i] = -sum(background[i])
    r = permutation(RC)
    assert mul(c, r) == mul(r, c)
    assert mul(background, c) == mul(c, background)
    assert mul(background, r) == mul(r, background)
    assert all(sum(row) == 0 for row in transpose(background))
    plus = scale(add(add(eye(N), c2), add(c, inverse)), Q(1, 4))
    minus_one = scale(minus(add(eye(N), c2), add(c, inverse)), Q(1, 4))
    imaginary = minus(minus(eye(N), plus), minus_one)
    assert mul(c, plus) == mul(inverse, plus) == plus
    assert mul(c, minus_one) == mul(inverse, minus_one) == scale(minus_one, -1)
    assert mul(c2, imaginary) == scale(imaginary, -1)
    assert mul(mul(inverse, inverse), imaginary) == scale(imaginary, -1)
    i, j = INDEX["AC"], INDEX["TT"]
    assert distance(i, j) == 2 and c[i][j] == 1 and inverse[i][j] == background[i][j] == 0
    positive = add(scale(background, 0.08), scale(minus(c, eye(N)), pi))
    zero = add(scale(background, 0.08), scale(minus(inverse, eye(N)), pi))
    for t in (1, 2, 3):
        almost(expm(scale(positive, t)), expm(scale(zero, t)))
    return 3


if __name__ == "__main__":
    cases = verify_rates()
    ratios = verify_pair_ratios()
    recovered = verify_conditioning()
    aliases = verify_alias()
    print(f"Verified orbit counts and {cases} exact generators, {ratios} signed-lag recoveries, "
          f"{recovered} conditional block entries, and the exact cycle identities "
          f"with {aliases} integer-time exponential checks.")
