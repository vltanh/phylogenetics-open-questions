"""Independent proposal, moment, rational arithmetic and optimization checks."""
from collections import defaultdict
from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from example import candidate, experiment
from linked import Alignment, Engine, Model
from search import Region, grid_fit, horizons


def ancestor(n, gaps, mu):
    return Model((), (0,) * n, (), (), gaps, mu)


def partitions(items):
    if not items:
        yield ()
    else:
        x, *rest = items
        for blocks in partitions(rest):
            yield ((x,),) + blocks
            for k, block in enumerate(blocks):
                yield blocks[:k] + ((x,) + block,) + blocks[k + 1:]


def raw(engine, groups, pending, places, tag):
    """Literal labeled proposals, including unsuccessful draws and each refresh letter."""
    net, data = engine.net, engine.data
    n = len(data)
    ids = [next(j for j, g in enumerate(groups) if i in g) for i in range(n)]
    here = lambda i: tag is None or places[i] == tag
    out = defaultdict(Q)
    intensity = Q()

    def add(weight, family=ids, todo=pending, reject=False):
        nonlocal intensity
        intensity += weight
        if reject:
            return
        blocks = defaultdict(int)
        for i, k in enumerate(family):
            blocks[places[i], k] |= 1 << i
        state = (tuple(sorted((p, a) for (p, _), a in blocks.items())) if todo else (), todo)
        out[state] += weight

    add(net.refresh)
    for i in range(n):
        member = lambda j: ids[i] == ids[j] and places[i] == places[j]
        lead = not any(member(j) for j in range(i))
        for j in range(n):
            if (i < j and lead and here(i) and places[i] == places[j]
                    and not any(ids[j] == ids[k] and places[j] == places[k] for k in range(j))):
                add(1, [ids[i] if k == ids[j] else k for k in ids])
            else:
                add(1)
        for g, r in enumerate(net.gaps):
            if lead and here(i):
                add(r, [n if member(j) and data.pos[j] > g else k for j, k in enumerate(ids)])
            else:
                add(r)
        site = [j for j in range(n) if member(j) and data.pos[i] == data.pos[j]]
        for c in "ACGT":
            if i == min(site) and here(i):
                hit = [j for j in site if (1 << j) & pending]
                add(net.refresh / 4, todo=pending - sum(1 << j for j in hit),
                    reject=any(data.letters[j] != c for j in hit))
            else:
                add(net.refresh / 4)
    assert intensity == engine.lam
    return {s: x / intensity for s, x in out.items() if x}


def proposal_check():
    data = Alignment((0, 0, 1, 1), (0, 1, 0, 2), "AGCG")
    net = ancestor(2, (Q(3, 5), Q(1, 3)), Q(2, 3))
    engine = Engine(net, data)
    for groups in partitions(range(len(data))):
        for pattern in [((0, 0),), ((0, 1), (0, 2))]:
            labels = {i: pattern[k % len(pattern)] for k, g in enumerate(groups) for i in g}
            blocks = tuple(sorted((labels[g[0]], sum(1 << j for j in g)) for g in groups))
            tag = pattern[0] if len(pattern) > 1 else None
            for mask in range(1 << len(data)):
                state = (blocks if mask else (), mask)
                assert engine.row(state, tag) == raw(engine, groups, mask, labels, tag)


def pair_formula(mu, r, word):
    beta = 2 * mu
    marginal = 1 / (1 + beta)
    a = (3 + 2 * beta) * (3 + beta) + r * (1 + beta)
    joint = marginal ** 2 * (1 + beta ** 2 / (1 + 2 * beta + 2 * r * (1 - (3 + beta) / a)))
    one = ((6 + 2 * beta + r) * marginal + (3 + beta) * joint) / a
    zero = (marginal + 2 * one) / (3 + beta)
    assert (1 + 2 * beta + 2 * r) * joint == 1 + 2 * r * one
    assert (3 + 2 * beta + r) * one == 2 * marginal + joint + r * zero
    assert (6 + 2 * beta) * zero == 2 * marginal + 4 * one
    c, d = [3 if a == b else -1 for a, b in zip(word[:2], word[2:])]
    return (1 + (c + d) * marginal + c * d * joint) / 256


def moment_check():
    net = ancestor(2, (1,), Q(1, 2))
    mass = Q()
    for word in product("ACGT", repeat=4):
        score = Engine(net, Alignment.from_rows((word[:2], word[2:]))).evaluate(0)
        assert score.radius == 0 and score.value == pair_formula(net.refresh, Q(1), word)
        mass += score.value
    assert mass == 1
    for mu in (Q(1, 4), Q(1, 2), Q(2)):
        previous = Q(1)
        for gap in (Q(), Q(1, 3), Q(1), Q(7)):
            net = ancestor(2, (gap,), mu)
            for suffix in ("AA", "AC", "CA", "CG"):
                data = Alignment.from_rows(("AA", suffix))
                value = Engine(net, data).evaluate(0).value
                assert value == pair_formula(mu, gap, "AA" + suffix)
                if suffix == "AA":
                    assert value < previous
                    previous = value
    assert pair_formula(Q(1, 2), Q(), "AAAA") == Q(7, 256)
    assert pair_formula(Q(1, 2), Q(1), "AAAA") == Q(229, 8704)
    triple = Engine(ancestor(3, (), Q(1, 2)), Alignment.from_rows(("A", "A", "A")))
    assert triple.evaluate(0).value == Q(15, 128)
    sparse = ancestor(2, (Q(1, 4), Q(3, 4)), Q(1, 2))
    value = lambda a: Engine(sparse, Alignment.from_rows((a, "A?A"))).evaluate(0).value
    assert value("A?A") == Q(229, 8704)
    assert value("ACA") == Q(229, 34816)


def series_check():
    net = candidate(Q(1, 3), Q(3, 7))
    engine = Engine(net, Alignment.from_rows(("CG", "AC")))
    t, tag = Q(2, 13), (0, 2)
    dist = engine.route({engine.initial: Q(1)}, 0)
    plain = dist
    out, total = defaultdict(Q), Q()
    for m in range(9):
        w = (net.intensity(4) * t) ** m / factorial(m)
        total += w
        for s, a in plain.items():
            out[s] += w * a
        expected = {s: y / total for s, y in out.items()}
        assert engine.edge(dist, tag, t, m) == expected
        plain = engine.step(plain, tag)
    data = Alignment.from_rows(("A", "A"))
    trees = Model(((2,), (2,)), (0, 1), ((Q(1, 4),), (Q(1, 4),)), (1, 1), (), Q(1, 2))
    engine = Engine(trees, data)
    # Rational alternating-series brackets for exp(-1/4).
    exp_sum = lambda m: sum(Q(-1, 4) ** j / factorial(j) for j in range(m + 1))
    analytic = lambda m: (1 + Q(3, 2) * exp_sum(m)) / 16
    exact_root = engine.evaluate(24)
    default = engine.evaluate(24, 400)
    for e in (exact_root, default):
        assert e.lower < analytic(29) < analytic(30) < e.upper
    small = engine.enter_root(6)
    for k in range(10):
        value = engine.evaluate(6, k).value
        assert value == sum(small.values())
        small = engine.step(small)
    assert Engine(ancestor(0, (), 1), Alignment.from_rows(())).evaluate(0, 0).value == 1


def region_check():
    data = Alignment.from_rows(("A", "C"))
    lo = Model(((1, 2), (2,)), (0, 1), ((0, 0), (Q(1, 4),)), (0, 1), (), Q(1, 2))
    hi = replace(lo, gamma=(1, 1))
    region = Region(lo, hi)
    result = grid_fit({"variable": region}, data, 18, 200, 3)
    assert result.model.gamma[0] == 0
    for j in range(13):
        g = Q(j, 12)
        x = replace(lo, gamma=(g, 1))
        score = Engine(x, data).evaluate(18)
        assert score.upper <= result.bound
    mu = replace(hi, time=((Q(1, 8), Q(1, 5)), (Q(1, 3),)), refresh=Q(3, 4))
    domain = Region(lo, mu)
    m, r = horizons({"box": domain}, data, Q(1, 100))
    assert domain.tolerance(2, m, m, r) < Q(1, 200)
    for cell in domain.cells(2):
        assert cell.width(2, 20, 80) <= domain.tolerance(2, 20, 80, 2)


def invalid_check():
    net = candidate(1, Q(1, 2))
    for make in [lambda: replace(net, gamma=(2,) * 5), lambda: replace(net, refresh=0),
                 lambda: replace(net, gaps=(-1,)), lambda: replace(net, refresh=0.5),
                 lambda: replace(net, parents=((0,),) + net.parents[1:]),
                 lambda: replace(net, parents=net.parents[:2] + ((3, 3),) + net.parents[3:]),
                 lambda: Alignment.from_rows(("AA", "A")), lambda: Alignment((0, 0), (1, 1), "AA"),
                 lambda: Engine(net, Alignment((3,), (0,), "A"))]:
        try:
            make()
        except ValueError:
            continue
        raise AssertionError("an invalid input was accepted")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    proposal_check()
    moment_check()
    series_check()
    region_check()
    invalid_check()
    experiment()
    print("Exact ancestry, proposal laws, topology and search checks passed.")
