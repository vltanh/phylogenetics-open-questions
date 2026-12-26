"""Check jump-count polynomials and the rare-branch expansion on small trees."""

from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import product
from math import factorial


TRUE4 = ((4, 0), (4, 1), (4, 5), (5, 2), (5, 3))
TRUE6 = ((6, 0), (6, 1), (6, 7), (7, 2), (7, 8),
         (8, 3), (8, 9), (9, 4), (9, 5))
FIT = ((-1, 1, 0), (1, -3, 2), (0, 2, -2))
TRUTH = ((-3, 1, 2), (1, -2, 1), (2, 1, -3))
STATES = range(3)
PI = [Fraction(1, 3)] * 3


def reroot(edges, root):
    graph = defaultdict(list)
    for u, v in edges:
        graph[u].append(v)
        graph[v].append(u)
    arcs = []

    def visit(u, blocked):
        for v in graph[u]:
            if v != blocked:
                arcs.append((u, v))
                visit(v, u)

    visit(root, None)
    return tuple(arcs)


def splits(edges, n):
    out = {}
    X = frozenset(range(n))
    for e in edges:
        seen = {e[1]}
        boundary = [e[1]]
        while boundary:
            u = boundary.pop()
            for f in edges:
                if f != e and u in f:
                    v = f[0] if u == f[1] else f[1]
                    if v not in seen:
                        seen.add(v)
                        boundary.append(v)
        this = frozenset(x for x in seen if x < n)
        out[e] = (min(sum(1 << x for x in this), sum(1 << x for x in X-this)), this)
    return out


def nni(edges, e, n, alternative):
    opposite = [v if u == e[1] else u for u, v in edges
                if e[1] in (u, v) and (u, v) != e]
    a = next(v if u == e[0] else u for u, v in edges if e[0] in (u, v) and (u, v) != e)
    b = opposite[alternative]
    moved = [f for f in edges if set(f) not in [{e[0], a}, {e[1], b}]]
    return reroot([*moved, (e[0], b), (e[1], a)], n)


def matrix_mul(A, B):
    n = len(A)
    return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def constant_matrix(value, n):
    return [[value if i == j else 0 for j in range(n)] for i in range(n)]


def shortest_coefficients(Q):
    n = len(Q)
    d = [[None]*n for _ in range(n)]
    c = [[None]*n for _ in range(n)]
    power = constant_matrix(1, n)
    for k in range(n):
        for i, j in product(range(n), repeat=2):
            if d[i][j] is None and power[i][j] > 0:
                d[i][j], c[i][j] = k, Fraction(power[i][j], factorial(k))
        power = matrix_mul(power, Q)
    assert all(x is not None for row in d for x in row)
    return d, c


def exact_score(edges, tips, d, alphabet):
    n = len(tips)
    return min(sum(d[state[u]][state[v]] for u, v in edges)
               for inner in product(alphabet, repeat=n-2) for state in [tips+inner])


def polynomial(edges, tips, d, c, split_ids):
    n = len(tips)
    best = None
    result = defaultdict(Fraction)
    for inner in product(STATES, repeat=n-2):
        state = tips+inner
        powers = [(e, d[state[e[0]]][state[e[1]]]) for e in edges]
        exponent = sum(k for _, k in powers)
        if best is not None and exponent > best:
            continue
        if best is None or exponent < best:
            best = exponent
            result.clear()
        coeff = PI[state[n]]
        for u, v in edges:
            coeff *= c[state[u]][state[v]]
        monomial = tuple(sorted((split_ids[e][0], power) for e, power in powers if power))
        result[monomial] += coeff
    return best, dict(result)


def true_coefficients(edges, lengths, n):
    result = defaultdict(Fraction)
    for e, a in zip(edges, lengths):
        _, descendants = splits(edges, n)[e]
        for g, h in product(STATES, repeat=2):
            if g != h and TRUTH[g][h]:
                y = tuple(h if x in descendants else g for x in range(n))
                result[y] += a*PI[g]*TRUTH[g][h]
    return result


def polynomial_eval(coefficients, times):
    result = Fraction(0)
    for mono, c in coefficients.items():
        for split, power in mono:
            c *= times[split] ** power
        result += c
    return result


def transition(Q, time):
    n = len(Q)
    kernel = constant_matrix(1, n)
    term = constant_matrix(Decimal(1), n)
    for k in range(1, 27):
        term = [[time*v/k for v in row] for row in matrix_mul(term, Q)]
        kernel = [[x+y for x,y in zip(a,b)] for a,b in zip(kernel, term)]
    return kernel


def prob(edges, kernels, tips):
    n = len(tips)
    value = Decimal(0)
    for labels in product(STATES, repeat=n-2):
        state = tips+labels
        term = Decimal(1)/3
        for (u, v), K in zip(edges, kernels):
            term *= K[state[u]][state[v]]
        value += term
    return value


def decimal(x):
    x = Fraction(x)
    return Decimal(x.numerator)/Decimal(x.denominator)


def check_expansion():
    n = 4
    lengths = [1, 2, 3, 4, 2]
    weights = true_coefficients(TRUE4, lengths, n)
    d, c = shortest_coefficients(FIT)
    model = nni(TRUE4, (4, 5), n, 0)
    ids = splits(model, n)
    z = {code: Fraction(i+2, 4) for i, (code, _) in enumerate(ids.values())}
    polys = {y: polynomial(model, y, d, c, ids) for y in weights}
    K = sum(weights[y]*k for y, (k, _) in polys.items())
    qbar = -sum(PI[g]*FIT[g][g] for g in STATES)
    C0 = -(Decimal(3).ln())
    C1 = sum(decimal(PI[g]*TRUTH[g][g]*sum(lengths)) * C0 for g in STATES)
    coeff = C1 - decimal(qbar*sum(z.values())) + sum(
        decimal(weights[y])*decimal(polynomial_eval(poly,z)).ln()
        for y, (_, poly) in polys.items())
    norms = []
    for eps in [Decimal("0.00025"), Decimal("0.000025"), Decimal("0.0000025"),
                Decimal("0.00000025"), Decimal("0.000000025")]:
        p = [transition(TRUTH, a*eps) for a in lengths]
        q = [transition(FIT, decimal(z[key])*eps) for key, _ in ids.values()]
        full = sum(prob(TRUE4, p, y)*prob(model,q,y).ln()
                   for y in product(STATES, repeat=n))
        scaled_error = abs((full-C0)/eps - decimal(K)*eps.ln() - coeff)
        norms.append(scaled_error)
    assert all(b < a/4 for a,b in zip(norms, norms[1:]))
    assert norms[-1] < Decimal("0.002")


def check_nni_polynomials():
    binary = [[0,1],[1,0]]
    d, c = shortest_coefficients(FIT)
    checks = 0
    for source, n in [(TRUE4, 4), (TRUE6, 6)]:
        weights = true_coefficients(source, range(1, len(source)+1), n)
        for e in source:
            if min(e) < n:
                continue
            A, B = (nni(source, e, n, k) for k in (0, 1))
            ids_A, ids_B = splits(A,n), splits(B,n)
            common = {i for i, _ in ids_A.values()} & {i for i, _ in ids_B.values()}
            for y in weights:
                k, p = polynomial(A, y, d, c, ids_A)
                assert (k, p) == polynomial(B, y, d, c, ids_B)
                assert all(i in common for monomial in p for i, _ in monomial)
                u, v = sorted(set(y))
                cut = exact_score(A, tuple(int(g == v) for g in y), binary, range(2))
                assert k == d[u][v]*cut
                checks += 1
    return checks


if __name__ == "__main__":
    getcontext().prec = 56
    checks = check_nni_polynomials()
    check_expansion()
    print(f"Checked {checks} exact NNI shortest-history polynomials and a sparse-generator likelihood expansion.")
