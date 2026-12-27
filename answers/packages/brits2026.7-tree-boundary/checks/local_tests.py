"""Cross-check the block algorithms against direct switch sums and integer powers."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

from intersections import (Block, IDENTITY, Law, Model, Signature, atom, atom_side,
                           greatest_ctmc, greatest_pair, intersect, match_signatures, stochastic, subset_sum, walsh)


def jc(x):
    return Q(1), Q(x), Q(x), Q(x)


HALF = jc("1/2")
SUB = (Q(1), Q("1/4"), Q(1), Q("1/4"))
TIPS = frozenset((1, 2, 4, 8, 15))
SUN = Block(5, tuple(range(5)), (Q("1/2"),), (HALF, HALF, IDENTITY, SUB, IDENTITY),
            ((0, 15, 1, 3, 7), (15, 0, 14, 12, 8)))
TRI = Block(3, (0, 0, 0, 1, 2), (Q("1/2"),), (HALF, HALF, HALF), ((0, 3, 1), (3, 0, 2)))


def whole(model, factors, degree=1):
    """Full table of degree powers by enumeration over all joint switches."""
    assert set(factors) == model.free
    records = []
    for switch in product(*(range(len(b.rows)) for b in model.blocks)):
        weight, edges = Q(1), []
        for b, w in zip(model.blocks, switch):
            weight *= prod(p if (w >> j) & 1 else 1-p for j, p in enumerate(b.probs))
            for f, side in zip(b.spectra, b.rows[w]):
                cut = sum(1 << i for i, port in enumerate(b.ports) if (side >> port) & 1)
                edges.append((cut, f))
        records.append((weight, edges))
    table = []
    for g in range(4**model.n):
        u = sum(w * prod(f[subset_sum(s, g)] for s, f in e) for w, e in records)
        table.append(u**degree * prod(f[subset_sum(s, g)] for s, f in factors.items()))
    return table


def ordinary_fourier(patterns, n):
    """Hadamard transform of ordinary-state probabilities, anchored at taxon n-1."""
    out = [Q(0)] * (4**n)
    for word, probability in zip(product(range(4), repeat=n), patterns, strict=True):
        out[sum(x << (2*i) for i, x in enumerate(word))] = probability
    for exponent in range(2*n):
        step = 1 << exponent
        for i in range(0, len(out), 2*step):
            for j in range(i, i+step):
                x, y = out[j], out[j+step]
                out[j], out[j+step] = x+y, x-y
    cut = (1 << (n-1)) - 1
    assert all(not x for i, x in enumerate(out) if subset_sum(2*cut+1, i))
    return [out[g ^ (subset_sum(2*cut+1, g) << (2*n-2))] for g in range(len(out))]


def transform_checks():
    rng = Random(16)
    for n in range(4):
        table = [Q(1)] + [Q(rng.randrange(1, 21), 21) for _ in range(4**n-1)]
        direct = [prod(a**(-1 if (r & g).bit_count() % 2 else 1) for g, a in enumerate(table))
                  for r in range(len(table))]
        assert walsh(table) == direct
        for mask, h in product(range(1, 1 << n), (1, 2, 3)):
            r = atom(mask, h)
            assert atom_side(r) == mask
            assert all((r & g).bit_count() % 2 == (h & subset_sum(mask, g)).bit_count() % 2
                       for g in range(len(table)))
    grid = [Q(i, 6) for i in range(1, 7)]
    for d in (1, 2, 4, 16, 64):
        for a, b, c in product(grid, repeat=3):
            assert stochastic(a**d, b**d, c**d, d) == (a + b <= 1+c)
    for d in (4, 16):
        # Near a rational equality and with nonrational roots on either side.
        unit = Q(1, 1 << 150)
        for gap in (-unit, unit):
            assert stochastic(Q(3, 4)**d + gap, Q(1, 2)**d, Q(1, 4)**d, d) == (gap < 0)
        assert stochastic(Q(1, 2), Q(1, 2), Q(1, 2), d)
    assert not Law("K3P", ctmc=True).accepts((Q(1), Q("1/8"), Q("1/2"), Q("1/2")))
    assert Law("K3P").accepts((Q(1), Q("1/8"), Q("1/2"), Q("1/2")))


def maximum_checks():
    grid = (Q(1, 4), Q(1, 2), Q(3, 4), Q(1))
    for model, continuous in product(("JC", "K2P", "K3P"), (False, True)):
        law = Law(model, ctmc=continuous)
        channels = [(Q(1), *xs) for xs in product(grid, repeat=3) if law.accepts((Q(1), *xs))]
        for a, b in product(channels, repeat=2):
            r = tuple(x/y for x, y in zip(a, b))
            result = greatest_pair(r, law)
            if result is None:
                assert model == "K3P" and not continuous
                assert not law.accepts(r) and not law.accepts(tuple(1/x for x in r))
                continue
            d, u, v = result
            assert law.accepts(u, d) and law.accepts(v, d)
            assert all(x == q**d*y for x, q, y in zip(u, r, v))
            assert all(x**d <= y for x, y in zip(a+b, u+v))
            if continuous:
                l = tuple(x**d/y for x, y in zip(a, u))
                assert law.accepts(l, d) and all(x**d == y*z for x, y, z in zip(b, v, l))
    assert greatest_pair((1, Q(1, 2), 1, 1), Law("K3P")) is None
    law = Law("K3P", ctmc=True)
    tips = frozenset({1, 2, 4})
    x = (Q(1), Q(1, 2), Q(1, 2), Q(1, 4))
    y = (Q(1), Q(1, 4), Q(1, 2), Q(1, 2))
    a = Model(3, tips | {3}, (Block(2, (0, 1, 1), (), (x,), ((1,),)),))
    b = Model(3, tips | {5}, (Block(2, (0, 1, 1), (), (y,), ((1,),)),))
    top = greatest_ctmc(a, b, law)
    table = whole(a, top.left, top.degree)
    assert table == whole(b, top.right, top.degree)
    assert top.left[3] == top.right[5] == IDENTITY
    other = intersect(a, b, law)
    assert all(v**2 <= w for v, w in zip(whole(a, other.left, other.degree), table))


def fixed_core_checks():
    # Shared and one-sided free channels, including reciprocal corrections.
    n = 3
    law = Law("JC", strict=True, ctmc=True)
    unit = Model(n, frozenset())
    channel = Block(2, (0, 0, 1), (), (HALF,), ((1,),))
    fixed = Model(n, frozenset(), (channel,))
    adjust = Model(n, frozenset({3}))
    for left, right in ((adjust, fixed), (fixed, adjust), (adjust, Model(n, adjust.free, (channel,)))):
        j = intersect(left, right, law)
        assert j and whole(left, j.left, j.degree) == whole(right, j.right, j.degree)
        assert any(j.ratios[s] != IDENTITY for s in j.ratios)
    assert not intersect(fixed, unit, law)
    assert not intersect(adjust, unit, law)
    assert intersect(adjust, unit, Law("JC"))
    assert not intersect(Model(3, frozenset({3})), Model(3, frozenset({5})), law)
    # A common ratio obeys the model equalities precisely in the Kimura cases.
    a = Signature.target(3, [Q(1)]*64)
    b = Signature.target(3, [SUB[subset_sum(3, g)] for g in range(64)])
    assert not match_signatures(a, {3}, b, {3}, Law("JC"))
    for k in ("K2P", "K3P"):
        assert match_signatures(a, {3}, b, {3}, Law(k, strict=True, ctmc=True))
    # Unused ports, multiple switches and a pair of blocks sharing a taxon partition.
    b = Block(3, (0, 2, 2), (Q(2, 5), Q(1, 3)), (HALF, jc("1/4")),
              ((0, 4), (1, 4), (3, 7), (5, 1)))
    mixed = Model(3, frozenset(), (b, channel))
    expected = Signature.target(3, whole(mixed, {}))
    assert mixed.signature(law) == expected
    assert mixed.explain(expected, law) == (64, {})
    frozen = Model(3, frozenset(), (Block(2, (0, 0, 1), (Q(1),), (HALF,), ((0,), (1,))),))
    try:
        frozen.signature(law)
    except ValueError as err:
        assert "inheritance" in str(err)
    else:
        raise AssertionError("interior convention accepted a frozen switch")
    assert intersect(frozen, fixed, law, endpoints=True)
    assert not intersect(mixed, unit, law)
    big = Model(50, frozenset(1 << i for i in range(49)), (
        Block(3, tuple(i % 3 for i in range(50)), TRI.probs, TRI.spectra, TRI.rows),))
    assert intersect(big, big, law)


def five_sunlet():
    model = Model(5, TIPS, (SUN,))
    table = whole(model, {s: HALF for s in model.free})
    target = Signature.target(5, table)
    for k in ("K2P", "K3P"):
        law = Law(k, ctmc=True)
        degree, edges = model.explain(target, law)
        assert whole(model, edges, degree) == [q**degree for q in table]
        support = target.tree(law, 4)
        assert support and set(support) == TIPS | {3, 12}
        core = (Q(1), Q(1, 2), Q(1), Q(1, 2))
        pendant = (Q(1), Q(5, 16), Q(1, 4), Q(5, 16))
        assert support[3] == support[12] == tuple(x**degree for x in core)
        assert support[15] == tuple(x**degree for x in pendant)
        for internal in ({12, 14}, {3, 7}):
            assert Model(5, TIPS | internal).explain(target, law) is None
        tree = Model(5, frozenset(support))
        assert whole(tree, support) == [q**degree for q in table]
    assert target.tree(Law("JC"), 4) is None
    assert target.tree(Law("K3P"), 0) is None
    return table


def non_tree():
    common = TIPS | {7}
    law = Law("JC", ctmc=True)
    n = Model(5, common | {3}, (TRI,))
    m = Model(5, common | {5}, (TRI,))
    witness = intersect(n, m, law)
    assert witness.left[3] == witness.right[5] == IDENTITY
    assert whole(n, witness.left, witness.degree) == whole(m, witness.right, witness.degree)
    assert not intersect(n, m, Law("JC", strict=True))
    table = whole(n, {s: HALF if s in common else IDENTITY for s in n.free})
    target = Signature.target(5, table)
    assert target.tree(Law("K3P"), 4) is None
    for model, side in ((n, 3), (m, 5)):
        degree, edges = model.explain(target, law)
        assert edges[side] == IDENTITY
        assert whole(model, edges, degree) == [q**degree for q in table]
        assert not model.explain(target, Law("JC", strict=True))
    return table


def run(tree_distribution, sunlet, two_switches):
    transform_checks()
    maximum_checks()
    fixed_core_checks()
    edges, cycle, leaves = sunlet((IDENTITY, SUB, IDENTITY))
    patterns = zip(*(tree_distribution(tree, leaves) for tree in two_switches(edges, cycle)),
                   strict=True)
    assert ordinary_fourier(((a+b)/2 for a, b in patterns), 5) == five_sunlet()
    table = non_tree()
    for first, second in ((1, 2), (2, 1)):
        # Rooted cherry {0, first} sits inside the attachment {0,1,2}.
        edges = {(5, 6): HALF, (5, 7): HALF, (6, 7): HALF, (5, 8): HALF, (8, 9): IDENTITY,
                 (0, 9): HALF, (first, 9): HALF, (second, 8): HALF, (3, 6): HALF, (4, 7): HALF}
        patterns = zip(*(tree_distribution({e: a for e, a in edges.items() if e != cut}, leaves)
                         for cut in ((5, 7), (6, 7))), strict=True)
        assert ordinary_fourier(((a+b)/2 for a, b in patterns), 5) == table
    print("Verified exact block, free split, target and ordinary-state comparisons.")
