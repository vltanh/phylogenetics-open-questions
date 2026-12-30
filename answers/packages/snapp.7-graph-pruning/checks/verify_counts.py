"""Independent checks of the truncated count calculation using exact and decimal arithmetic."""

from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
from random import Random
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from counts import (distribution, dyadic, enclose, evidence, evolve, poisson_order,
                    posterior, pulse_table, relative, schedule, states, transition)
from graph_pruning import Graph, estimate_site
from verify import moment_reference, one_epoch


def bern(a, x):
    return prod((p**a[2*i])*((1-p)**a[2*i+1]) for i, p in enumerate(x))


def differential(a, x, rates):
    """Direct derivatives by the product rule at strictly interior points."""
    ans = 0
    for i, (c, u, v, s, edges) in enumerate(rates):
        r, w = a[2*i:2*i+2]
        p = x[i]
        first = r/p - w/(1-p)
        second = first**2 - r/p**2 - w/(1-p)**2
        drift = u*(1-p)-v*p+s*p*(1-p)+sum(m*(x[j]-p) for j, m in edges)
        ans += drift*first + c*p*(1-p)*second/2
    return ans*bern(a, x)


def generator_check(data):
    root, epochs, _ = schedule(data["model"])
    rates = epochs[0][1]
    for a in states(4, 5):
        loss, terms = transition(a, rates, 6)
        assert all(w > 0 for w in terms.values())
        for x in (root, (Q(1, 5), Q(8, 9)), (Q(1, 2), Q(1, 2))):
            assert (sum(w*bern(b, x) for b, w in terms.items()) - loss*bern(a, x)
                    == differential(a, x, rates))
    # Do not use the integer Horner recurrence to compute this reference.
    keys = list(states(4, 3))
    t = Q(1, 3)
    den = 11
    old = [i % den for i, _ in enumerate(keys)]
    vect, scale, k = evolve(keys, rates, 3, t, old, den, 8)
    mat = {a: transition(a, rates, 3) for a in keys}
    c = max(loss for loss, _ in mat.values())
    assert k == poisson_order(t*c, 8)
    norm = sum((t*c)**i / factorial(i) for i in range(k+1)) + 2*(t*c)**(k+1)/factorial(k+1)
    partial = dict.fromkeys(keys, Q(0))
    v = {a: Q(x, den) for a, x in zip(keys, old, strict=True)}
    for j in range(k+1):
        for a in keys:
            partial[a] += v[a]*t**j/factorial(j)
        v = {a: (c-loss)*v[a]+sum(w*v[b] for b, w in row.items()) for a, (loss, row) in mat.items()}
    assert all(partial[a]/norm == Q(value, scale) for a, value in zip(keys, vect, strict=True))


def pulse_check():
    old = (Q(5, 9), Q(3, 4))
    keys = list(states(4, 5))
    den = 36**5
    values = [int(den*bern(a, old)) for a in keys]
    weights = (((0, Q(1, 3)), (1, Q(2, 3))), ((0, Q(1)),))
    mixed = ((old[0]+2*old[1])/3, old[0])
    keys, out, d = pulse_table(keys, values, den, weights, 5)
    for a, v in zip(keys, out, strict=True):
        assert Q(v, d) == bern(a, mixed)


def decimal(q):
    return D(q.numerator)/D(q.denominator)


def bracket(result, wanted, bits):
    lo, hi, _ = result
    assert decimal(lo) <= wanted <= decimal(hi), (decimal(lo), wanted, decimal(hi))
    assert (hi-lo)*(1 << bits) <= lo
    m, e = dyadic(lo, bits+3, False)
    n, f = dyadic(hi, bits+3, True)
    assert m*Q(2)**e <= lo <= hi <= n*Q(2)**f


def analytic(data):
    # No drift or mutation. The marginal diffusion is the logistic flow.
    for s in (-1, 1):
        model = one_epoch(2, Q(2, 7), 1, selection=Q(s))
        p = 2*D(s).exp() / (5+2*D(s).exp())
        bracket(relative(model, [1, 0], bits=12), p*(1-p), 12)
        # With pure births the entire missing mass can be computed independently.
        cap = 7
        _, defect, _ = distribution(model, cap, 60)
        q = D(-1).exp()
        survival = sum((j+1) * q**2 * (1-q)**j for j in range(cap-1))
        assert 0 <= decimal(defect) - (1-survival) < D(2)**-59
    # Chronological pulse followed by migration across a population boundary.
    model = {"samples": {"B": 1, "A": 2}, "root": {"C": Q(1, 4), "D": Q(3, 4)},
             "epochs": [{"drift": {"A": 0, "B": 0}, "migration": [("A", "B", 1)],
                         "duration": Q(1, 3), "pulse": {"A": {"C": 1}, "B": {"D": 1}}},
                        {"drift": {"D": 0, "C": 0}, "duration": 1, "mutation": {"D": [1, 1]}}]}
    b = D("0.5") + D("0.25")*D(-2).exp()
    a = b + (D("0.25")-b)*(-D(1)/3).exp()
    bracket(relative(model, [1, 1, 0], 24), a*(1-a)*b, 24)
    bracket(relative(model, [1, 1, 0], 24, counts=True), 2*a*(1-a)*b, 24)
    kept = 1 - (1-a)**2*(1-b) - a*a*b
    bracket(relative(model, [1, 1, 0], 24, polymorphic=True), a*(1-a)*b/kept, 24)
    # Distinct from the signed monomial moment integrator in verify.py.
    params = ((0.7, 0.5), ((0.05, 0.13), (0.08, 0.02)), (0.2, -0.15), (0.31, 0.17))
    reference = moment_reference((0.31, 0.69), 0.24, params, 18, 350)
    interval = enclose(data["model"], data["observed"], 10)
    assert float(interval[0]) < reference < float(interval[1])
    print("Two-deme labelled bounds", float(interval[0]), float(interval[1]))


def boundary():
    m = one_epoch(2, Q(1, 10**500), 0)
    assert relative(m, [1, 0], 24, True)[:2] == (Q(1, 2),)*2
    graph = Graph(2, (0, 1), {0: 1e-20, 1: 1e-20}, ()).exact()
    kept = 1 - graph.probability((0, 0)) - graph.probability((1, 1))
    assert kept > 0 and graph.probability((1, 0)) == kept/2
    tiny = one_epoch(3, Q(1, 10**120), Q(1, 4), drift=Q(1, 3))
    lo, hi, _ = relative(tiny, [1, 0, 0], 12, True)
    assert 0 < lo <= hi <= 1 and (hi-lo)*4096 <= lo
    zero = one_epoch(3, 0, 4, drift=1, selection=2)
    assert relative(zero, [1, 1, 0], 24)[:2] == (0, 0)
    try:
        evidence(zero, [1, 0, 0], True)
        raise AssertionError("A null conditioning event must be rejected.")
    except ValueError:
        pass
    equal = one_epoch(2, 0.375, 0)
    assert estimate_site(equal, (0, 1), Random(7), True)[0] == 0.5
    mono = one_epoch(2, 1, 0)
    grid = [(1, m), (2, equal), (2, mono)]
    a, b, c = posterior(grid, m["samples"], [[1, 0], [0, 0]], bits=12)
    f = lambda x: x*(1-x)**3
    u, v = f(m["root"]["A"]), 2*f(Q(3, 8))
    assert a == (u/(u+v),)*2 and b == (v/(u+v),)*2 and c == (0, 0)
    reachable = {"samples": {"Y": 2}, "root": {"X": 0, "Y": 0},
                 "epochs": [{"drift": {"Y": 0, "X": 0}, "duration": 1,
                             "migration": [["Y", "X", 1]], "mutation": {"X": [1, 0]}}]}
    p = 1-2/D(1).exp()
    bracket(relative(reachable, [1, 1], 12), p*p, 12)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    instance = json.loads((ROOT / "examples" / "two-demes.json").read_text(), parse_float=Q)
    generator_check(instance)
    pulse_check()
    with localcontext() as ctx:
        ctx.prec = 70
        analytic(instance)
        boundary()
    print("Generator, pulses, truncation, support, conditioning and finite-prior checks passed.")
