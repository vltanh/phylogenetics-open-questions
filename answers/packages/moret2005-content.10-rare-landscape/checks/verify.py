"""Exact cut and polynomial identities and high-precision finite-state likelihood checks."""

from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import product
from math import factorial


TRUE4 = ((4, 0), (4, 1), (4, 5), (5, 2), (5, 3))
TRUE6 = ((6, 0), (6, 1), (6, 7), (7, 2), (7, 8),
         (8, 3), (8, 9), (9, 4), (9, 5))
BALANCED6 = ((6, 7), (7, 0), (7, 1), (6, 8), (8, 2),
             (8, 3), (6, 9), (9, 4), (9, 5))
BINARY = ((0, 1), (1, 0))
UNIFORM = (Fraction(1, 3),) * 3
PI = (Fraction(1, 2), Fraction(1, 3), Fraction(1, 6))
STATES = range(3)
METRIC = ((0, Fraction(3, 2), 2), (Fraction(3, 2), 0, 1), (2, 1, 0))


def decimal(x):
    x = Fraction(x)
    return Decimal(x.numerator) / Decimal(x.denominator)


def generator(pi, weights, cycle=0):
    """Stationary flows on the triangle with an optional directed circulation."""
    flow = [[0]*3 for _ in STATES]
    for i, w in enumerate(weights):
        j = (i+1) % 3
        flow[i][j], flow[j][i] = Fraction(w+cycle, 12), Fraction(w, 12)
    for i in STATES:
        flow[i][i] = -sum(flow[i])
    q = tuple(tuple(v/pi[i] for v in row) for i, row in enumerate(flow))
    assert all(sum(row) == 0 for row in q)
    assert all(sum(pi[i]*q[i][j] for i in STATES) == 0 for j in STATES)
    assert exit_rate(pi, q) > 0
    return q


def exit_rate(pi, rate):
    return -sum(pi[i]*rate[i][i] for i in range(len(pi)))


def models(edges, pi):
    choices = (generator(pi, (1, 2, 3), 1), generator(pi, (0, 1, 0)),
               generator(pi, (2, 0, 1), 2), generator(pi, (0, 0, 0), 2))
    return {e: choices[i % len(choices)] for i, e in enumerate(edges)}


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
    leaves = frozenset(range(n))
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
        side = leaves.intersection(seen)
        left = sum(1 << x for x in side)
        right = sum(1 << x for x in leaves-side)
        out[e] = (min(left, right), side)
    assert len({code for code, _ in out.values()}) == len(edges)
    return out


def nni(edges, e, root, alternative):
    def children(u):
        return [v if w == u else w for w, v in edges if u in (w, v) and (w, v) != e]

    a, b = children(e[0])[0], children(e[1])[alternative]
    moved = [f for f in edges if set(f) not in ({e[0], a}, {e[1], b})]
    return reroot([*moved, (e[0], b), (e[1], a)], root)


def matrix_mul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def shortest_coefficients(q, pi):
    """Compare positive shortest walks with the first nonzero matrix power."""
    states = range(len(pi))
    d = [[None]*len(pi) for _ in states]
    c = [[None]*len(pi) for _ in states]
    power = identity(len(pi))
    offdiag = [[q[i][j] if i != j else 0 for j in states] for i in states]
    walks = identity(len(pi))
    for k in states:
        for i, j in product(states, repeat=2):
            if d[i][j] is None:
                assert walks[i][j] == power[i][j] >= 0
                if walks[i][j]:
                    d[i][j] = k
                    c[i][j] = Fraction(walks[i][j], factorial(k))
        power = matrix_mul(power, q)
        walks = matrix_mul(walks, offdiag)
    for i, j in product(states, repeat=2):
        assert d[i][j] is not None and d[i][j] == d[j][i]
        assert pi[i]*c[i][j] == pi[j]*c[j][i] > 0
    return d, c


def exact_score(edges, tips, d):
    return min(sum(d[state[u]][state[v]] for u, v in edges)
               for inner in product(range(len(d)), repeat=len(tips)-2)
               for state in [tips+inner])


def polynomial(edges, tips, d, c, pi, ids):
    root = edges[0][0]
    best = None
    result = defaultdict(Fraction)
    for inner in product(range(len(pi)), repeat=len(tips)-2):
        state = tips+inner
        powers = [d[state[u]][state[v]] for u, v in edges]
        exponent = sum(powers)
        if best is not None and exponent > best:
            continue
        if best is None or exponent < best:
            best = exponent
            result.clear()
        coeff = pi[state[root]]
        for u, v in edges:
            coeff *= c[state[u]][state[v]]
        monomial = tuple(sorted((ids[e][0], k) for e, k in zip(edges, powers) if k))
        result[monomial] += coeff
    assert result and all(a > 0 for a in result.values())
    assert all(sum(k for _, k in monomial) == best for monomial in result)
    return best, dict(result)


def true_coefficients(edges, n, pi, rates, scales):
    result = defaultdict(Fraction)
    for e, (_, side) in splits(edges, n).items():
        for g, h in product(range(len(pi)), repeat=2):
            if g != h and rates[e][g][h]:
                y = tuple(h if x in side else g for x in range(n))
                result[y] += scales[e]*pi[g]*rates[e][g][h]
    assert sum(result.values()) == sum(scales[e]*exit_rate(pi, rates[e]) for e in edges)
    return result


def edge_weights(edges, pi, rates, scales, d):
    return {e: scales[e]*sum(pi[g]*rates[e][g][h]*d[g][h]
                             for g, h in product(range(len(pi)), repeat=2))
            for e in edges}


def polynomial_eval(coefficients, times):
    result = Fraction(0)
    for mono, c in coefficients.items():
        for split, power in mono:
            c *= times[split] ** power
        result += c
    return result


def leading_k(weights, polys):
    return sum(w*polys[y][0] for y, w in weights.items())


def objective(weights, polys, z, gamma):
    total = -decimal(gamma*sum(z.values()))
    for y, w in weights.items():
        r = polynomial_eval(polys[y][1], z)
        assert r > 0
        total += decimal(w)*decimal(r).ln()
    return total


def check_scale(weights, polys, z, gamma):
    k = leading_k(weights, polys)
    assert k >= sum(weights.values()) > 0
    optimum = k/(gamma*sum(z.values()))
    best = {i: a*optimum for i, a in z.items()}
    assert sum(best.values()) == k/gamma
    target = objective(weights, polys, best, gamma)
    for t in (Fraction(1, 3), Fraction(3, 2)):
        probe = {i: a*t for i, a in best.items()}
        value = objective(weights, polys, probe, gamma)
        assert value < target
        assert abs(value-target-decimal(k)*(decimal(t).ln()-decimal(t)+1)) < Decimal("1e-55")


def check_nni(source, e, n, pi, rates, scales, fit):
    weights = true_coefficients(source, n, pi, rates, scales)
    d, c = shortest_coefficients(fit, pi)
    w = edge_weights(source, pi, rates, scales, d)
    v = edge_weights(source, pi, rates, scales, METRIC)
    assert min(w.values()) > 0 and min(v.values()) > 0
    a = nni(source, e, e[0], 0)
    b = nni(source, e, e[1], 1)
    ar = reroot(a, 2*n-3)
    ids_a, ids_b, ids_r = splits(a, n), splits(b, n), splits(ar, n)
    shared = {i for i, _ in ids_a.values()} & {i for i, _ in ids_b.values()}
    ids = splits(source, n)
    assert shared == {i for edge, (i, _) in ids.items() if edge != e}
    for f, (_, side) in ids.items():
        expected = 2 if f == e else 1
        binary = tuple(int(x in side) for x in range(n))
        assert exact_score(source, binary, BINARY) == 1
        assert exact_score(a, binary, BINARY) == exact_score(b, binary, BINARY) == expected

    poly_a, poly_b = {}, {}
    parsimony = 0
    for y in weights:
        k, p = poly_a[y] = polynomial(a, y, d, c, pi, ids_a)
        poly_b[y] = polynomial(b, y, d, c, pi, ids_b)
        assert (k, p) == poly_b[y] == polynomial(ar, y, d, c, pi, ids_r)
        assert all(i in shared for monomial in p for i, _ in monomial)
        u, v_state = sorted(set(y))
        binary = tuple(int(g == v_state) for g in y)
        cut = exact_score(a, binary, BINARY)
        assert k == d[u][v_state]*cut
        if cut == 1:
            assert len(p) == 1 and sum(p.values()) == pi[u]*c[u][v_state]
        else:
            assert cut == 2 and len(p) >= 2
        score = exact_score(a, y, METRIC)
        assert score == METRIC[u][v_state]*cut
        parsimony += weights[y]*score
    assert leading_k(weights, poly_a) == leading_k(weights, poly_b) == sum(w.values())+w[e]
    assert parsimony == sum(v.values())+v[e]
    z = {code: Fraction(i+1, 7) for i, code in enumerate(sorted(shared))}
    gamma = exit_rate(pi, fit)
    baseline = objective(weights, poly_a, z, gamma)
    assert baseline == objective(weights, poly_b, z, gamma)
    check_scale(weights, poly_a, z, gamma)
    for model, polys in ((ids_a, poly_a), (ids_b, poly_b)):
        central, = {i for i, _ in model.values()}-shared
        probe = {**z, central: Fraction(2, 3)}
        loss = baseline-objective(weights, polys, probe, gamma)
        assert abs(loss-decimal(gamma*probe[central])) < Decimal("1e-55")
    return w[e]


def check_neighbors():
    for source, n in [(TRUE4, 4), (TRUE6, 6), (BALANCED6, 6)]:
        for pi in (PI, UNIFORM):
            if pi == UNIFORM:
                fit = ((-1, 1, 0), (1, -3, 2), (0, 2, -2))
                truth = ((-3, 1, 2), (1, -2, 1), (2, 1, -3))
                rates = dict.fromkeys(source, truth)
            else:
                fit = generator(pi, (1, 3, 0))
                rates = models(source, pi)
            scales = {e: Fraction(i+1) for i, e in enumerate(source)}
            penalties = {e: check_nni(source, e, n, pi, rates, scales, fit)
                         for e in source if min(e) >= n}
            if n == 6 and pi == PI:
                first, last = sorted(penalties, key=penalties.get)[::2]
                assert penalties[first] < penalties[last]
                scales[first] *= 2*penalties[last]/penalties[first]
                assert check_nni(source, first, n, pi, rates, scales, fit) > penalties[last]


def transition(q, time):
    """Uniformization using a Poisson mixture of nonnegative transition powers."""
    nu = max(-q[i][i] for i in STATES)
    jump = [[decimal(int(i == j)+Fraction(q[i][j], nu)) for j in STATES] for i in STATES]
    assert min(map(min, jump)) >= 0
    mu = decimal(nu)*time
    assert 0 <= mu < Decimal("0.03")
    mass = (-mu).exp()
    power = identity(len(STATES))
    kernel = [[Decimal(0) for _ in STATES] for _ in STATES]
    for k in range(40):
        kernel = [[v+mass*u for u, v in zip(a, b)] for a, b in zip(power, kernel)]
        power = matrix_mul(power, jump)
        mass *= mu/(k+1)
    assert mass < Decimal("1e-90")
    assert all(abs(sum(row)-1) < Decimal("1e-58") for row in kernel)
    return kernel


def law(edges, n, pi, kernels):
    root = edges[0][0]
    out = defaultdict(Decimal)
    for state in product(STATES, repeat=2*n-2):
        term = decimal(pi[state[root]])
        for e in edges:
            term *= kernels[e][state[e[0]]][state[e[1]]]
        out[state[:n]] += term
    assert abs(sum(out.values())-1) < Decimal("1e-56")
    return out


def prune(edges, tips, pi, kernels):
    """Sum child subtrees before multiplying into each parent row."""
    partial = {i: [Decimal(x == g) for g in STATES] for i, x in enumerate(tips)}
    for e in reversed(edges):
        u, v = e
        row = partial.setdefault(u, [Decimal(1)]*len(STATES))
        for g in STATES:
            row[g] *= sum(kernels[e][g][h]*partial[v][h] for h in STATES)
    return sum(decimal(p)*w for p, w in zip(pi, partial[edges[0][0]]))


def check_expansion(pi, rates, fit, scales, model, z, matched=False):
    source = TRUE4
    weights = true_coefficients(source, 4, pi, rates, scales)
    d, c = shortest_coefficients(fit, pi)
    ids = splits(model, 4)
    patterns = list(product(STATES, repeat=4))
    polys = {y: polynomial(model, y, d, c, pi, ids) for y in patterns}
    expected = {y: decimal(polynomial_eval(p, z)) for y, (_, p) in polys.items()}
    k = leading_k(weights, polys)
    gamma = exit_rate(pi, fit)
    truth_k = sum(edge_weights(source, pi, rates, scales, d).values())
    assert k >= truth_k
    contrast = {y: polys[y][0]-exact_score(source, y, d) for y in patterns}
    b = [pi[g]*sum(scales[e]*rates[e][g][g] for e in source) for g in STATES]
    assert sum(b) + sum(weights.values()) == 0
    c0 = sum(decimal(p)*decimal(p).ln() for p in pi)
    c1 = sum(decimal(v)*decimal(p).ln() for v, p in zip(b, pi))
    coeff = c1 + objective(weights, polys, z, gamma)
    if matched:
        assert k == truth_k == gamma*sum(z.values())
    else:
        assert k > truth_k

    errors = []
    for eps in map(Decimal, ("0.00025", "0.000025", "0.0000025", "0.00000025", "0.000000025")):
        p = {e: transition(rates[e], decimal(scales[e])*eps) for e in source}
        q = {e: transition(fit, decimal(z[ids[e][0]])*eps) for e in model}
        truth, candidate = law(source, 4, pi, p), law(model, 4, pi, q)
        for y in patterns:
            assert abs(prune(source, y, pi, p)-truth[y]) < Decimal("1e-55")
            assert abs(prune(model, y, pi, q)-candidate[y]) < Decimal("1e-55")
        assert min(candidate.values()) > 0
        if pi == PI and not matched:
            assert truth[(0, 1, 1, 1)] == 0
            assert truth[(1, 1, 1, 2)] > 0
        if matched:
            assert truth == candidate
        else:
            assert max(abs(truth[y]-candidate[y]) for y in patterns) > eps/100
        full = sum(truth[y]*candidate[y].ln() for y in patterns)
        log_error = abs((full-c0)/eps-decimal(k)*eps.ln()-coeff)
        slope_error = abs(sum(truth[y]*contrast[y] for y in patterns)/eps-decimal(k-truth_k))
        poly_error = max(abs(candidate[y]/eps**polys[y][0]-expected[y]) for y in patterns)
        atom_error = max(abs((truth[y]-decimal(pi[y[0]]))/eps-decimal(b[y[0]]))
                         if len(set(y)) == 1 else abs(truth[y]/eps-decimal(weights.get(y, 0)))
                         for y in patterns)
        errors.append((log_error, slope_error, poly_error, atom_error))

    for sequence in zip(*errors):
        if all(x < Decimal("1e-55") for x in sequence):
            continue
        assert all(b < a/4 for a, b in zip(sequence, sequence[1:])), sequence
        assert sequence[-1] < Decimal("0.002"), sequence


def check_diamond():
    """Distinct shortest routes can contribute to the same monomial."""
    pi = tuple(Fraction(i+1, 10) for i in range(4))
    q = [[Fraction(0) for _ in pi] for _ in pi]
    for a, b, conductance in ((0, 1, 1), (0, 2, 2), (1, 3, 3), (2, 3, 1)):
        q[a][b] = Fraction(conductance, 10)/pi[a]
        q[b][a] = Fraction(conductance, 10)/pi[b]
    for i, row in enumerate(q):
        row[i] = -sum(row)
    d, c = shortest_coefficients(q, pi)
    assert d[0][3] == 2
    assert c[0][3] == (q[0][1]*q[1][3]+q[0][2]*q[2][3])/2
    y = (0, 0, 3, 3)
    direct = defaultdict(Fraction)
    for center in range(4):
        factors = []
        weight = pi[center]
        for tip, value in enumerate(y):
            power = d[center][value]
            if power:
                factors.append((min(1 << tip, 15-(1 << tip)), power))
            weight *= c[center][value]
        direct[tuple(sorted(factors))] += weight
    assert len(direct) == 3
    for k in (0, 1):
        model = nni(TRUE4, (4, 5), 4+k, k)
        assert polynomial(model, y, d, c, pi, splits(model, 4)) == (4, direct)


def check_quartets():
    scales = dict(zip(TRUE4, map(Fraction, (1, 2, 3, 4, 2))))
    a = nni(TRUE4, (4, 5), 4, 0)
    b = nni(TRUE4, (4, 5), 5, 1)
    ids = splits(a, 4)
    z = {key: Fraction(i+2, 4) for i, (key, _) in enumerate(ids.values())}
    fit = ((-1, 1, 0), (1, -3, 2), (0, 2, -2))
    truth = ((-3, 1, 2), (1, -2, 1), (2, 1, -3))
    check_expansion(UNIFORM, dict.fromkeys(TRUE4, truth), fit, scales, a, z)

    rates = models(TRUE4, PI)
    fit = generator(PI, (1, 3, 0))
    assert any(PI[i]*q[i][j] != PI[j]*q[j][i]
               for q in rates.values() for i, j in product(STATES, repeat=2))
    rates[(4, 0)] = rates[(4, 1)]
    z[ids[(4, 5)][0]] = 0
    check_expansion(PI, rates, fit, scales, a, z)
    for model in (a, b):
        code = splits(model, 4)
        times = {e: decimal(z.get(code[e][0], 0))*Decimal("0.001") for e in model}
        fitted = law(model, 4, PI, {e: transition(fit, times[e]) for e in model})
        if model == a:
            contracted = fitted
        else:
            assert max(abs(fitted[y]-contracted[y]) for y in fitted) < Decimal("1e-55")
    check_expansion(PI, dict.fromkeys(TRUE4, fit), fit, scales, TRUE4,
                    {key: scales[e] for e, (key, _) in splits(TRUE4, 4).items()}, matched=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization to enable assertions.")
    getcontext().prec = 66
    check_neighbors()
    check_diamond()
    print("Exact shortest histories, nonuniform rerooting, NNI ties and scale checks passed.")
    check_quartets()
    print("Uniformized laws, pruning, rare-pattern and score expansions passed.")
