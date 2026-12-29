"""Independent finite checks of the uniform metric encodings."""

from itertools import combinations, product
from math import isclose
from random import Random

from instances import Network, topology
from native_models import Program, incoming, pps
from signed_labeling import Energy, decompose
from uniform import LABELS, Metric, Uniform, ternary_cover


def metric_minimum(metric):
    """Minimize a generic three-label instance by an independent one-hot integer program."""
    costs, le, eq = {}, [], []
    for v, triple in enumerate(metric.unary):
        eq.append(({(v, i): 1 for i in LABELS}, 1))
        for i in LABELS:
            costs[v, i] = triple[i]
    for (u, v), w in metric.edges.items():
        delta = ("edge", u, v)
        costs[delta] = w
        for i in LABELS:
            le.append(({(u, i): 1, (v, i): -1, delta: -1}, 0))
    return Program(costs, le, eq).solve(True)


def local_paths():
    graph = Metric()
    a, b = graph.vertex(), graph.vertex()
    graph.repel(a, b, 1)
    for left, right in product(LABELS, repeat=2):
        best = min(graph.value([0, left, right, *aux]) for aux in product(LABELS, repeat=4))
        bound = 4 - ((left == 1) != (right == 1))
        assert best >= bound
        if 2 not in (left, right):
            assert best == bound
    energy = Energy({0: (-4, 2), 1: (2, -3), 2: (0, 1)},
                    {(0, 1): -5, (1, 2): 2, (0, 2): 7}, -3)
    cover = ternary_cover(energy)
    minimum = min(energy.value(dict(enumerate(x))) for x in product((0, 1), repeat=3))
    assert isclose(cover.correction + metric_minimum(cover.metric), minimum, abs_tol=1e-8)
    for z in product(LABELS, repeat=len(cover.metric.unary)-1):
        z = [0, *z]
        assert energy.value(cover.bits(z)) <= cover.correction + cover.metric.value(z)


def example_networks():
    # A reticulation feeding another directly.
    stacked = Network([None], [])
    u = stacked.add(0)
    v = stacked.add(0)
    stacked.add(u, label=0)
    h = stacked.add(u, v)
    k = stacked.add(h, v)
    stacked.add(k, label=1)

    # A branch with two reticulation children can carry no state.
    empty = Network([None], [])
    a = empty.add(0)
    b = empty.add(0)
    empty.add(empty.add(a, b), label=0)
    empty.add(empty.add(a, b), label=1)

    # Consecutive reticulations separated by a tree vertex.
    deep = Network([None], [])
    a = deep.add(0)
    b = deep.add(0)
    deep.add(a, label=0)
    h = deep.add(a, b)
    c = deep.add(h)
    d = deep.add(b)
    deep.add(c, label=1)
    deep.add(d, label=0)
    deep.add(deep.add(c, d), label=1)
    topology(deep, tree_child=True)
    try:
        decompose(deep)
    except ValueError:
        pass
    else:
        raise AssertionError("a second reticulation on a path violates semi-simplexity")
    yield Network([1], []), (1,)
    yield Network([1], []), (0, 1)
    yield Network([None, 1, 0], [(0, 1), (0, 2)]), (0, 1)
    yield Network([None, 4, 9], [(0, 1), (0, 2)]), (0, 4, 9)
    yield stacked, (0, 1)
    yield empty, (0, 1)
    yield deep, (0, 1)
    yield deep, (0, 1, 2)


def feasible_sets(net, alphabet):
    """Enumerate the source lineage program on the topologically ordered test networks."""
    parents = incoming(net)
    assert all(a < b for a, b in net.edges)
    choices = [set(s) for k in range(len(alphabet)+1) for s in combinations(alphabet, k)]
    sets = {}

    def search(v, cost):
        if v == len(net.labels):
            yield dict(sets), cost
            return
        label = net.labels[v]
        candidates = choices if label is None else [{label}]
        if v == net.root:
            for a in candidates:
                if len(a) == 1:
                    sets[v] = a
                    yield from search(v+1, cost)
            return
        capacity = sum(len(sets[u]) for u in parents[v])
        history = set().union(*(sets[u] for u in parents[v]))
        for a in candidates:
            if len(a) <= capacity:
                sets[v] = a
                yield from search(v+1, cost+len(a-history))

    yield from search(0, 0)


def uniform_case(net, alphabet):
    model = Uniform(net, alphabet)
    graph = model.metric
    n, q = len(net.labels), len(alphabet)
    assert model.blocks <= 17*n*q*q + 4*n + 16*n*q
    assert len(model.change) == (n-1)*q
    assert all(u < v and w > 0 for (u, v), w in graph.edges.items())
    assert all(len(t) == 3 and min(t) >= 0 for t in graph.unary)
    assert len(graph.paths) == 4 * model.blocks
    optimum = float("inf")
    unused = False
    for sets, cost in feasible_sets(net, alphabet):
        unused |= any(not states for states in sets.values())
        z = model.extend(sets)
        assert model.decode(z) == model.safe_decode(z) == sets
        assert graph.value(z) == model.shift + cost
        optimum = min(optimum, cost)
    assert isclose(optimum, pps(net, alphabet).solve(True), abs_tol=1e-8)
    def check_error(z):
        score = graph.value(z)
        decoded = model.safe_decode(z)
        cost = next(c for sets, c in feasible_sets(net, alphabet) if sets == decoded)
        assert 0 <= cost - optimum <= score - model.shift - optimum
        if score <= model.shift + len(model.change):
            assert decoded == model.decode(z)
        else:
            assert all(len(s) == 1 for s in decoded.values())

    high = [2] * len(graph.unary)
    assert graph.value(high) > model.shift + len(model.change)
    check_error(high)
    if n <= 3 and q <= 2:
        assert isclose(optimum + model.shift, metric_minimum(graph), abs_tol=1e-8)
        atom_ids = tuple(model.member.values()) + tuple(model.change.values())
        best = float("inf")
        for bits in product((0, 1), repeat=len(atom_ids)):
            z = [0] * len(graph.unary)
            for i, b in zip(atom_ids, bits, strict=True):
                z[i] = b
            model.complete(z)
            score = graph.value(z)
            paid = sum(z[i] for i in model.change.values())
            sums = sum((max(0, r.residual(z)) if r.inequality else r.residual(z))**2
                       for r in model.rows)
            assert score == model.shift + paid + 2 * model.multiplier * sums
            if score <= model.shift + len(model.change):
                decoded = model.decode(z)
                assert any(sets == decoded and cost <= paid
                           for sets, cost in feasible_sets(net, alphabet))
            check_error(z)
            best = min(best, score)
        assert best == model.shift + optimum
    rng = Random(6403)
    for _ in range(10):
        z = [rng.choice(LABELS) for _ in graph.unary]
        paid = sum(z[i] == 1 for i in model.change.values())
        assert graph.value(z) >= model.shift + paid
        check_error(z)
    return unused


def check_uniform():
    local_paths()
    unused = [uniform_case(net, alphabet) for net, alphabet in example_networks()]
    assert any(unused)
