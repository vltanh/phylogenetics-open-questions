"""Exact displayed metric, quartet decoder, and length-fiber regression."""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt, prod


def average(law, f):
    return sum(w * f(x) for w, x in law)


def sqrt_fraction(x):
    result = F(isqrt(x.numerator), isqrt(x.denominator))
    assert result**2 == x
    return result


def decode(law, labels, noise=None):
    """Decode exact rational moments when the reconstructed gaps are rational."""
    pairs = list(combinations(labels, 2))
    ind = {pair: i for i, pair in enumerate(pairs)}
    mean = tuple(average(law, lambda x: x[i]) for i in range(len(pairs)))
    centered = [
        (w, tuple(xi - mi for xi, mi in zip(x, mean))) for w, x in law
    ]
    recovered = {}
    mixed = half = 0
    for a, b, c, d in combinations(labels, 4):
        pairings = [
            (ind[a, b], ind[c, d]),
            (ind[a, c], ind[b, d]),
            (ind[a, d], ind[b, c]),
        ]
        for positive, negative in combinations(pairings, 2):
            def evaluate(x):
                return sum(x[i] for i in positive) - sum(x[i] for i in negative)

            v, t, q = (
                average(centered, lambda x: evaluate(x)**degree)
                for degree in (2, 3, 4)
            )
            variance_noise = F(0)
            if noise is not None:
                variance_noise = evaluate(noise)**2 / 3
                v -= variance_noise
                q -= 6 * v * variance_noise + 3 * variance_noise**2
            if not v:
                continue
            assert v > 0
            residual = q - v**2 - t**2 / v
            if residual:
                assert residual > 0
                mixed += 1
                continue
            gap = sqrt_fraction((t / v)**2 + 4*v)
            p = (1 - t / (v*gap)) / 2
            g = tuple(
                average(centered, lambda x: x[i] * evaluate(x))
                - (noise[i] * evaluate(noise) / 3 if noise is not None else 0)
                for i in range(len(pairs))
            )
            vector = tuple(gap * gi / v for gi in g)
            pivot = next(component for component in vector if component)
            line = tuple(component / pivot for component in vector)
            if pivot < 0:
                p, vector = 1 - p, tuple(-x for x in vector)
            previous = recovered.setdefault(line, (p, vector))
            assert previous == (p, vector)
            half += p == F(1, 2)
    return mean, tuple(recovered.values()), mixed, half


LABELS = tuple(sorted(["a", "b", "h", "A", "B", "H"]))
EDGES = [
    ("h1", "a1", F(1)), ("h1", "b1", F(4)),
    ("a1", "c1", F(2)), ("b1", "c1", F(3)),
    ("h2", "a2", F(2)), ("h2", "b2", F(3)),
    ("a2", "c2", F(5)), ("b2", "c2", F(7)),
    ("c1", "c2", F(6)),
    ("a1", "a", F(1)), ("b1", "b", F(1)), ("h1", "h", F(2)),
    ("a2", "A", F(1)), ("b2", "B", F(1)), ("h2", "H", F(2)),
]
PROBS = (F(1, 2), F(1, 3))


def paths(switches):
    removed = {1 - switches[0], 5 - switches[1]}
    graph = {}
    for i, (a, b, _) in enumerate(EDGES):
        if i not in removed:
            graph.setdefault(a, []).append((b, i))
            graph.setdefault(b, []).append((a, i))
    for a, b in combinations(LABELS, 2):
        visit = [(a, None, ())]
        while visit:
            node, previous, path = visit.pop()
            if node == b:
                yield path
                break
            visit.extend(
                (nxt, node, path + (i,))
                for nxt, i in graph[node]
                if nxt != previous
            )
        else:
            raise AssertionError((a, b, switches))


def law(lengths):
    return [
        (
            prod(p if s else 1-p for s, p in zip(switches, PROBS)),
            tuple(sum(lengths[i] for i in path) for path in paths(switches)),
        )
        for switches in product(range(2), repeat=2)
    ]


def rank(rows):
    pivots = {}
    for row in rows:
        for i in sorted(pivots):
            scale = row[i]
            row = [a - scale*b for a, b in zip(row, pivots[i])]
        if any(row):
            i = next(i for i, v in enumerate(row) if v)
            pivots[i] = [v / row[i] for v in row]
    return len(pivots)


if __name__ == "__main__":
    lengths = [length for _, _, length in EDGES]
    truth = law(lengths)
    mean, recovered, mixed, half = decode(truth, LABELS)
    assert len(recovered) == 2 and mixed and half
    rebuilt = {
        tuple(
            m + sum((s-p)*u[i] for s, (p, u) in zip(switches, recovered))
            for i, m in enumerate(mean)
        ): prod(p if s else 1-p for s, (p, _) in zip(switches, recovered))
        for switches in product(range(2), repeat=len(recovered))
    }
    assert rebuilt == {d: w for w, d in truth}

    noise = tuple(F(i % 3 - 1) for i in range(len(mean)))
    noisy = [
        (w * error_prob, tuple(z + e * direction for z, direction in zip(d, noise)))
        for w, d in truth
        for e, error_prob in [(-1, F(1, 6)), (0, F(2, 3)), (1, F(1, 6))]
    ]
    assert decode(noisy, LABELS, noise) == (mean, recovered, mixed, half)

    # One allowed transfer per hybrid gives the entire linear nullspace here.
    basis = [(0, 1, 11), (4, 5, 14)]
    constraints = [
        [F(i in path) for i in range(len(EDGES))]
        for switches in [(0, 0), (1, 0), (0, 1)]
        for path in paths(switches)
    ]
    assert rank(constraints) == len(EDGES) - len(basis)
    for incoming1, incoming2, bridge in basis:
        transferred = lengths.copy()
        transferred[incoming1] -= F(1, 2)
        transferred[incoming2] -= F(1, 2)
        transferred[bridge] += F(1, 2)
        assert law(transferred) == truth

    # A change in the incoming length difference can preserve the mean alone.
    slid = lengths.copy()
    slid[0] += F(1, 2)
    slid[1] -= F(1, 2)
    assert decode(law(slid), LABELS)[0] == mean
    assert law(slid) != truth
    print("Verified both switch laws, fourth-moment error correction, and the length fiber.")
