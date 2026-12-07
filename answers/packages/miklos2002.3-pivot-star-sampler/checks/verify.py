"""Exact arithmetic on two-symbol words with rational TKF91 parameters."""

from fractions import Fraction as F
from itertools import product
from math import prod

BACKGROUND = (F(2, 3), F(1, 3))


def params(u):
    # lambda=1, mu=2, u=exp(-time).
    beta = (1 - u) / (2 - u)
    return beta, 2 * beta, u**2, 1 - 2 * beta - u**2


def substitute(u, a, b):
    return u * (a == b) + (1 - u) * BACKGROUND[b]


def suffix_tables(x, y, u):
    theta, delta, survival, newborn = params(u)
    length = len(y)
    f = [[F(0)] * (length + 1) for _ in range(len(x) + 1)]
    g = [[F(0)] * (length + 1) for _ in range(len(x) + 1)]
    f[-1][-1] = F(1)
    for j in reversed(range(len(x) + 1)):
        for q in reversed(range(length + 1)):
            if j < len(x):
                f[j][q] = delta * f[j + 1][q]
                if q < length:
                    head = survival * substitute(u, x[j], y[q]) + newborn * BACKGROUND[y[q]]
                    f[j][q] += head * g[j + 1][q + 1]
            g[j][q] = (1 - theta) * f[j][q]
            if q < length:
                g[j][q] += theta * BACKGROUND[y[q]] * g[j][q + 1]
    return f, g


def exhaustive(x, y, u):
    theta, delta, survival, newborn = params(u)
    n = len(y)

    def run(q, size):
        return (1 - theta) * theta**size * prod(BACKGROUND[b] for b in y[q:q + size])

    def families(j, q):
        if j == len(x):
            if q == n:
                yield (), F(1)
            return
        for trace, weight in families(j + 1, q):
            yield (("empty", 0), *trace), delta * weight
        for size in range(n - q):
            for trace, weight in families(j + 1, q + size + 1):
                rest = run(q + 1, size) * weight
                yield (("survivor", size), *trace), survival * substitute(u, x[j], y[q]) * rest
                yield (("newborn", size + 1), *trace), newborn * BACKGROUND[y[q]] * rest

    for size in range(n + 1):
        for trace, weight in families(0, size):
            yield (("newborn", size), *trace), run(0, size) * weight


def traceback_law(x, y, u, f, g):
    """Enumerate the paths of the stochastic traceback with local choice probabilities."""
    theta, delta, survival, newborn = params(u)
    n = len(y)

    def run(j, q, size):
        parent = g[j][q]
        if parent == 0:
            return
        stop = (1 - theta) * f[j][q] / parent
        if stop:
            yield q, size, stop
        if q < n and g[j][q + 1]:
            step = theta * BACKGROUND[y[q]] * g[j][q + 1] / parent
            for end, count, weight in run(j, q + 1, size + 1):
                yield end, count, step * weight

    def family(j, q):
        if j == len(x):
            assert q == n
            yield (), F(1)
            return
        parent = f[j][q]
        empty = delta * f[j + 1][q] / parent
        if empty:
            for later, weight in family(j + 1, q):
                yield (("empty", 0), *later), empty * weight
        if q == n or g[j + 1][q + 1] == 0:
            return
        for tag, count, first in (
            ("survivor", 0, survival * substitute(u, x[j], y[q])),
            ("newborn", 1, newborn * BACKGROUND[y[q]]),
        ):
            choose = first * g[j + 1][q + 1] / parent
            for end, size, next_run in run(j + 1, q + 1, count):
                for later, weight in family(j + 1, end):
                    yield ((tag, size), *later), choose * next_run * weight

    for q, size, weight in run(0, 0, 0):
        for later, rest in family(0, q):
            yield (("newborn", size), *later), weight * rest


def prior(x):
    return F(1, 2) ** (len(x) + 1) * prod(BACKGROUND[a] for a in x)


def project(traces):
    columns = []
    for group in zip(*traces, strict=True):
        survivors = tuple(i for i, (tag, _) in enumerate(group) if tag == "survivor")
        if survivors:
            columns.append(("survivor", survivors))
        newborns = []
        for i, (_, count) in enumerate(group):
            for j in range(count):
                if j == len(newborns):
                    newborns.append([])
                newborns[j].append(i)
        columns.extend(("newborn", tuple(row)) for row in newborns)
    return tuple(columns)


def check():
    words = [x for size in range(4) for x in product(range(2), repeat=size)]
    rates = (F(1, 2), F(1, 3), F(2, 3))
    lik = {}
    n_trace = 0
    for u, x, y in product(rates, words, words):
        f, g = suffix_tables(x, y, u)
        direct = dict(exhaustive(x, y, u))
        likelihood = g[0][0]
        lik[u, x, y] = likelihood
        assert sum(direct.values()) == likelihood > 0
        sampled = dict(traceback_law(x, y, u, f, g))
        assert sampled == {h: w / likelihood for h, w in direct.items()}
        n_trace += len(sampled)
    assert all(prior(x) * lik[u, x, y] == prior(y) * lik[u, y, x]
               for u, x, y in product(rates, words, words))

    # Conditioning the independent proposal on this finite check domain
    # lets the discrete matrix be checked exhaustively. The algorithm is unbounded.
    observations = ((0, 1), (1,), (1, 0))
    matrix_checks = 0
    projection_checks = 0
    for pivot in range(len(rates)):
        reverse = {x: lik[rates[pivot], observations[pivot], x] for x in words}
        q = {x: value / sum(reverse.values()) for x, value in reverse.items()}
        w = {x: prod(lik[u, x, y] for j, (u, y) in
                     enumerate(zip(rates, observations)) if j != pivot) for x in words}
        evidence = sum(q[x] * w[x] for x in words)
        posterior = {x: q[x] * w[x] / evidence for x in words}
        joint_words = {x: prior(x) * prod(lik[u, x, y]
                       for u, y in zip(rates, observations)) for x in words}
        assert posterior == {x: a / sum(joint_words.values()) for x, a in joint_words.items()}
        kernel = {}
        for x in words:
            row = {z: q[z] * min(1, w[z] / w[x]) for z in words}
            row[x] += 1 - sum(row.values())
            assert sum(row.values()) == 1
            kernel[x] = row
        for x, z in product(words, repeat=2):
            assert posterior[x] * kernel[x][z] == posterior[z] * kernel[z][x]
            assert kernel[x][z] >= evidence * posterior[z]
            matrix_checks += 1
        for x in words:
            trace_lists = [list(exhaustive(x, y, u)) for u, y in zip(rates, observations)]
            for j, item in enumerate(product(*trace_lists)):
                traces, _ = zip(*item)
                marked = project(traces)
                assert marked == project([trace[:1] + (("empty", 0),) + trace[1:] for trace in traces])
                assert tuple(sum(i in mask for _, mask in marked) for i in range(len(rates))) == tuple(map(len, observations))
                projection_checks += 1
                if j >= 20:
                    break

    print(f"Checked {len(lik)} likelihood/reversibility identities, {n_trace} traceback weights, "
          f"{matrix_checks} MH matrix entries and {projection_checks} visible projections.")


if __name__ == "__main__":
    check()
