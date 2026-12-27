"""Exact display enumeration, independent inversion and finite data comparisons."""
from collections import defaultdict
from decimal import Decimal, localcontext
from pathlib import Path
from random import Random
import sys
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt, prod

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from distance_moments import compare, displays, reconstruct, reports, scan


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


def round_trip(labels, edges, switches):
    law = displays(labels, edges, switches)
    recovered_edges, recovered_switches = reconstruct(labels, law)
    assert len(recovered_edges) == len(edges)
    assert len(recovered_switches) == len(switches)
    assert displays(labels, recovered_edges, recovered_switches) == law
    return law


def random_cactus(sizes, seed, joint_hybrids=False):
    rng = Random(seed)
    edges, switches, labels = [], [], []

    def edge(a, b):
        edges.append((a, b, F(rng.randint(1, 6), rng.randint(1, 4))))

    free = []
    for i, size in enumerate(sizes):
        node = [(i, j) for j in range(size)]
        p = rng.choice((F(1, 2), F(1, 4), F(3, 4), F(1, 3), F(6, 7)))
        switches.append((len(edges), len(edges) + 1, p))
        edge(node[0], node[1])
        edge(node[0], node[-1])
        for a, b in zip(node[1:-1], node[2:]):
            edge(a, b)
        if free:
            if joint_hybrids:
                edge(free.pop(0), node.pop(0))
            else:
                edge(free.pop(rng.randrange(len(free))), node.pop(rng.randrange(size)))
        free.extend(node)
    for i, a in enumerate(free):
        if i % 4 == 0:
            vertex = ("fork", i)
            edge(a, vertex)
            for _ in range(2):
                label = len(labels)
                labels.append(label)
                edge(vertex, label)
        else:
            label = len(labels)
            labels.append(label)
            edge(a, label)
    rng.shuffle(labels)
    return labels, edges, switches


def test_topology():
    round_trip((0, 1), [(0, 1, 5)], [])
    round_trip((0, 1, 2), [(0, 3, 5), (1, 3, 2), (2, 3, 7)], [])
    round_trip((0, 1, 2, 3), [(0, 4, 1), (1, 4, 1), (4, 5, 2), (2, 5, 1), (3, 5, 1)], [])
    for seed in range(4):
        for sizes in ((4,), (5,), (7,), (4, 4), (5, 4), (4, 5, 4)):
            round_trip(*random_cactus(sizes, seed))
    round_trip(*random_cactus((5, 5), 91, joint_hybrids=True))

    # The middle nonhybrid port has zero response for these balanced lengths.
    edges = [(0, 1, 1), (0, 3, 1), (1, 2, 1), (2, 3, 1)] + [(i, i + 4, 1) for i in range(4)]
    labels = range(4, 8)
    original = round_trip(labels, edges, [(0, 1, F(1, 2))])
    rotated = round_trip(labels, edges, [(0, 2, F(1, 2))])
    assert rotated != original
    assert displays(labels, edges, [(1, 0, F(1, 2))]) == original


def decimal(f):
    return Decimal(f.numerator) / Decimal(f.denominator)


def test_fit(truth, moved, slid):
    candidates = [truth, moved, slid]
    weights = (F(2), F(3), F(5))
    eta = F(1, 8)
    alphabet = set().union(*candidates)
    base = {x: F(1, len(alphabet)) for x in alphabet}
    P, _, Q = [reports(m, base, eta) for m in candidates]
    assert sum(P.values()) == sum(Q.values()) == 1
    assert min(P.values()) > 0 and min(Q.values()) > 0 and P != Q
    assert compare(candidates, [], weights)[1] == (F(1, 5), F(3, 10), F(1, 2))
    losses = {}
    for x in alphabet:
        values, prob = compare(candidates, [x], weights, eta)
        assert prob[0] / prob[1] == weights[0] / weights[1]
        assert values[0] == values[1]
        for i, model in [(0, P), (2, Q)]:
            assert values[i] == sum((m - (y == x)) ** 2 for y, m in model.items())
        losses[x] = values[2] - values[0]
    delta = sum(P[x] * losses[x] for x in alphabet)
    assert delta == sum((P[x] - Q[x]) ** 2 for x in alphabet) > 0
    var = sum(P[x] * (losses[x] - delta)**2 for x in alphabet)
    with localcontext() as ctx:
        ctx.prec = 60
        affinity = sum(decimal(P[x] * Q[x]).sqrt() for x in alphabet)
        assert 0 < affinity < 1
        for n in range(1, 4):
            mass = wrong = error = F(0)
            for data in product(alphabet, repeat=n):
                prob = prod(P[x] for x in data)
                scores, post = compare(candidates, data, weights, eta)
                assert sum(post) == 1
                assert post[0] / post[1] == weights[0] / weights[1]
                assert scores[2] - scores[0] == sum(losses[x] for x in data)
                mass += prob
                wrong += prob * post[2]
                error += prob * (scores[2] <= scores[0])
            assert mass == 1
            assert decimal(wrong) < decimal(weights[2] / weights[0]).sqrt() * affinity ** n
            assert error <= var / (n * delta**2)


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
    switches = [(0, 1, PROBS[0]), (4, 5, PROBS[1])]
    base = round_trip(LABELS, EDGES, switches)
    assert base == rebuilt
    oriented = scan(LABELS, base)
    assert oriented == (mean, recovered)
    for atoms in [[(-1, F(1, 6)), (0, F(2, 3)), (1, F(1, 6))], [(-1, F(2, 3)), (2, F(1, 3))]]:
        err = {tuple(n * a for n in noise): p for a, p in atoms}
        observed = defaultdict(F)
        for x, p in base.items():
            for y, q in err.items():
                observed[tuple(i + j for i, j in zip(x, y))] += p * q
        assert scan(LABELS, observed, err) == oriented
        assert displays(LABELS, *reconstruct(LABELS, observed, err)) == base

    test_fit(base, {d: w for w, d in law(transferred)}, {d: w for w, d in law(slid)})
    test_topology()
    print("Reconstruction, error correction, length fibers and finite fit checks passed.")
