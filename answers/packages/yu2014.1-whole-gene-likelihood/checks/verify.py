"""Exact comparisons against full-history integration, gate and optimization checks."""

import sys
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))

from dated import History, cells, corners, fit_orders, histories
from genes import Arc, Compiler, Network, Node, binary_networks, mix, topology, trio
from scale import binary_trees, dated_stress, distinct_stress, stress
from tape import Tape


def joins(F):
    for i, j in combinations(range(len(F)), 2):
        b = F[i] | F[j]
        yield tuple(sorted(F[:i]+F[i+1:j]+F[j+1:]+(b,))), b


@lru_cache(maxsize=None)
def ordinary(F):
    """Exit weights in the signed monomial basis, without conditioning on a target tree."""
    d = comb(len(F), 2)
    terms = defaultdict(Q)
    terms[F, (), d] = Q(1)
    for G, merged in joins(F):
        for (A, history, j), c in ordinary(G).items():
            weight = c/(d-j)
            H = (merged,)+history
            terms[A, H, j] += weight
            terms[A, H, d] -= weight
    return terms


def all_trees(net, origins, x):
    """Sum probabilities over all pair histories and independent routes."""
    def read(i):
        return x[i] if isinstance(i, str) else Q(i)

    distribution = Counter()
    start = [[1 << j for j, v in enumerate(origins) if v == i] for i in range(len(net.rows)+1)]
    clades = tuple(1 << i for i in range(len(origins)))

    def ancestral(F, t, w):
        if len(F) == 1:
            distribution[frozenset(t)] += w
            return
        for G, b in joins(F):
            ancestral(G, t+(b,), w/comb(len(F), 2))

    def vertex(i, state, t, w):
        if i == len(net.rows):
            ancestral(tuple(state[i]), t, w)
            return
        node = net.rows[i]
        edges = (node.first, node.second) if node.second else (node.first,)
        blocks = state[i]
        p = read(node.gamma)
        for indices in product(range(len(edges)), repeat=len(blocks)):
            weights = prod(p if j == 0 else 1-p for j in indices)
            exits = [ordinary(tuple(b for j, b in zip(indices, blocks) if j == k)).items()
                     for k in range(len(edges))]
            for choice in product(*exits):
                copy = [list(s) for s in state]
                mass, old = w*weights, t
                for arc, ((A, history, k), c) in zip(edges, choice):
                    copy[arc.parent].extend(A)
                    mass *= c*read(arc.z)**k
                    old += history
                vertex(i+1, copy, old, mass)

    vertex(0, start, clades, Q(1))
    return distribution


def check_distribution(net, origins):
    n = len(origins)
    tape = Tape()
    compiler = Compiler(tape)
    roots = {topology(t, n): compiler.locus(net, origins, [t])
             for t in binary_trees(tuple(range(n)))}
    labels = sorted({v for row in net.rows for v in
                     (row.gamma, row.first.z, row.second.z if row.second else 1)
                     if isinstance(v, str)})
    for x in ({v: Q(i+1, i+3) for i, v in enumerate(labels)}, dict.fromkeys(labels, Q(1))):
        full = all_trees(net, origins, x)
        vals = tape.forward(x)
        assert set(full) <= set(roots)
        assert all(vals[r] == full[t] >= 0 for t, r in roots.items())
        assert sum(vals[r] for r in roots.values()) == 1


def integration():
    for r in (0, 1):
        for net in binary_networks(3, r):
            check_distribution(net, (0, 1, 2))
    check_distribution(trio(), (0, 1, 1, 2))
    net = Network((Node(Arc(1, "a"), Arc(2, "b"), "p"),
                   Node(Arc(2, "c"), Arc(3, "d"), "q"), Node(Arc(3, "e"))))
    check_distribution(net, (0, 0, 1, 2))
    check_distribution(Network((Node(Arc(1, "t")),)), (0, 0, 0, 0, 0))
    check_distribution(Network(()), (0, 0, 0, 0))
    for d in range(1, 16):
        tape = Tape()
        values = tuple(tape.constant(Q((j+5)**2, 503)) for j in range(d+1))
        root = mix(tape, "x", values)
        while len(values) > 1:
            values = tuple(tape.draw("x", b, a) for a, b in zip(values, values[1:]))
        for x in (0, 1, Q(3, 7), Q(4, 13)):
            v = tape.forward({"x": x})
            assert v[root] == v[values[0]]
    print("Signed integration, clade enumeration, independent parent choices and Bernstein tests passed.")


def forward_signals(tape, x, key, heads):
    """Independent forward directional derivatives for a single log weight."""
    vals = tape.forward(x)
    out = []
    for gate in tape.gates:
        if gate[0] == "const":
            d = Q(0)
        else:
            i, j = gate[1:3]
            if gate[0] == "add":
                d = out[i]+out[j]
            elif gate[0] == "mul":
                d = vals[i]*out[j]+vals[j]*out[i]
            else:
                p = x[gate[3]]
                d = p*out[i]+(1-p)*out[j]
                if key == gate[3]:
                    d += p*vals[i] if heads else (1-p)*vals[j]
        out.append(d)
    return out


def optimize():
    t = Tape()
    c = Compiler(t)
    trees = (((0, 1), 2), ((1, 2), 0), ((0, 2), 1))
    s = (0, 1, 2)
    net = trio()
    a, b, d = [c.locus(net, s, [g]) for g in trees]
    repeated = c.locus(net, s, [(2, (1, 0))])
    assert a == repeated
    mixed = c.locus(net, s, trees[:2])
    weights = {a: 5, b: 3, d: 1, mixed: 2}
    joint = t.joint(weights)
    best_point = {"g": Q(2, 3), "x": Q(1, 4), "y": Q(1, 2)}
    value = t.forward(best_point)
    assert [value[i] for i in (a, b, d)] == [Q(11, 18), Q(5, 18), Q(1, 9)]
    assert value[mixed] == (value[a]+value[b])/2
    assert value[joint] == prod(value[i]**k for i, k in weights.items())
    heads, tails = t.backward(best_point, value, {joint: 1})
    for key in best_point:
        assert heads[key] == forward_signals(t, best_point, key, True)[joint]
        assert tails[key] == forward_signals(t, best_point, key, False)[joint]
    y = t.step(best_point, weights)
    gain = t.forward(y)[joint]-value[joint]
    assert gain >= value[joint]*sum((y[i]-best_point[i])**2/(y[i]*(1-y[i])) for i in y) > 0
    assert all(0 < p < 1 for p in y.values())
    z = {v: Q(0) for v in t.names}
    half = {v: Q(1, 2) for v in t.names}
    one = {v: Q(1) for v in t.names}
    top = t.forward(z, one)[joint]
    for lo, hi in ((z, half), (half, one)):
        cap = t.forward(lo, hi)[joint]
        assert cap <= top
        for u in product(range(3), repeat=3):
            x = {k: lo[k]+(hi[k]-lo[k])*q/2 for k, q in zip(best_point, u)}
            assert t.forward(x)[joint] <= cap

    # Frequencies 5:3:1 are attained exactly on an interior grid.
    t = Tape()
    c = Compiler(t)
    r = [c.locus(net, s, [g]) for g in trees]
    roots = {0: t.joint({r[0]: 5, r[1]: 3, r[2]: 1})}
    for i, tr in enumerate(binary_networks(3, 0), 1):
        fixed = Network(tuple(Node(Arc(node.first.parent, "x")) for node in tr.rows))
        ids = [c.locus(fixed, s, [g]) for g in trees]
        roots[i] = t.joint([ids[0]]*5+[ids[1]]*3+[ids[2]])
    winner, x, score = t.grid(roots, 4)
    assert winner == 0 and score == Q(5, 9)**5 * Q(3, 9)**3 * Q(1, 9)
    assert [t.forward(x)[i] for i in r] == [Q(5, 9), Q(3, 9), Q(1, 9)]
    print(f"Grid winner = hybrid, score = {score}, parameters = {x}")

    # A one-parameter comparison with a known closed-form maximum.
    t = Tape()
    k = t.draw("q", 1, 0)
    out = t.mul(k, t.draw("q", 0, 1))
    label, x, val, bound = t.search({"A": out, "B": t.constant(Q(1, 5))}, Q(99, 100))
    assert label == "A" and x["q"] == Q(1, 2) and Q(99, 100)*bound <= val == Q(1, 4) <= bound
    assert t.search({"A": out}, Q(99, 100), 0)[3] > val


def dates():
    net = trio()
    s = (0, 1, 2)
    a = (None, (1, 2), (3, 4))
    b = (None, (2, 4), (1, 6))
    T = ((3,), (4, 5), (6,))
    assert T in cells(net, 3, 3)
    (A,) = histories(net, 3, s, T, a)
    (B,) = histories(net, 3, s, T, b)
    assert A == History((0, 0, 0, 1, 1, 0, 1), (("g", True),))
    assert B == History((0, 0, 0, 0, 1, 0, 1), (("g", False),))
    tape = Tape()
    z = (Q(1, 2),)*7
    outputs = (A.score(tape, z), B.score(tape, z))
    p = Q(2, 5)
    vals = tape.forward({"g": p})
    assert tuple(vals[i] for i in outputs) == (p/8, (1-p)/4)
    epochs = (Q(1, 4), Q(1, 8), Q(1, 4))
    data = ((s, (a,)), (s, (b,)), (s, (a, b)))
    terms = fit_orders(tape, net, 3, data, epochs)
    v = tape.forward({"g": p})
    here = [v[terms[T, j]] for j in corners(T, epochs)]
    exact = (p/8)*((1-p)/4)*(p/8+(1-p)/4)/2
    assert max(here) == p*(1-p)/2 > exact
    assert sum(here)/len(here) >= exact
    # For any route the conditional density is at most one.
    assert all(0 <= v[i] <= 1 for i in terms.values())
    assert tape.grid(terms, 2)[2] >= Q(1, 8)
    # A common rescaling of epochs gives an exactly rational inward perturbation.
    # Full transformed lengths 2^(-2m), with m pieces, give each reference slot 1/4.
    widths = [len(v)+1 for v in T]
    cap = tuple(Q(1, 4)**m for m in widths)
    values = fit_orders(tape, net, 3, data, cap)
    v = tape.forward({"g": p})
    winner = max(corners(T, cap), key=lambda j: v[values[T, j]])
    inward = tuple(Q(1, 2)**(1 + (m if z != 1 else 0))
                   for m, zset in zip(widths, (winner[:2], winner[2:5], winner[5:]))
                   for z in zset)
    assert all(0 < r < 1 for r in inward)
    assert tuple(map(prod, (inward[:2], inward[2:5], inward[5:]))) == cap
    i, j = A.score(tape, inward), B.score(tape, inward)
    val = tape.forward({"g": p})
    y = val[i]*val[j]*(val[i]+val[j])/2
    assert y >= v[values[T, winner]] * Q(1, 2)**(3+2+3)
    print("Dated histories, within-locus means, limiting corners and interior bound passed.")


def invalid():
    for f in (lambda: Network((Node(Arc(0, "x")),)), lambda: topology((0, 0), 2),
              lambda: topology((0, 1), 3), lambda: Node(Arc(3, 1), Arc(3, 1), "g"),
              lambda: Compiler(Tape()).locus(trio(), (0, 1), []),
              lambda: histories(trio(), 3, (0, 1), ((6, 3, 4, 5),), ((1, 2),)),
              lambda: histories(trio(), 3, (0, 1), ((3, 4, 5, 6),), ((1, 3),)),
              lambda: Tape().grid({}, 2), lambda: Arc(2, 0.5)):
        try:
            f()
        except ValueError:
            continue
        raise AssertionError("invalid input accepted")


if __name__ == "__main__":
    integration()
    optimize()
    dates()
    invalid()
    stress(n=8, steps=2)
    distinct_stress(5)
    dated_stress()
