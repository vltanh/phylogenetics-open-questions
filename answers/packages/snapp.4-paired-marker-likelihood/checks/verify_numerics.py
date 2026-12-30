"""Independent single-marker calculations and rare linked selection tests."""

from collections import defaultdict
from decimal import Context, localcontext
from decimal import Decimal as D
from fractions import Fraction as F
from itertools import product
from math import comb, isfinite, prod
from unittest.mock import patch

import linked


def snapp_reduction():
    """Bryant et al. (2012), equations (15), (16), (19), (20) in red counts."""
    u, v, t = D(1) / 3, D(3) / 7, D(1) / 4

    def act(distribution, c):
        out = defaultdict(D)
        for (n, r), p in distribution.items():
            out[n, r] -= p * (D(n * (n - 1) * c) / 2 + (n - r) * v + r * u)
            if r:
                out[n, r - 1] += p * (n - r + 1) * v
            if r > 1:
                out[n - 1, r - 1] += p * (r - 1) * n * c / 2
            if r < n:
                out[n, r + 1] += p * (r + 1) * u
            if r < n - 1:
                out[n - 1, r] += p * (n - r - 1) * n * c / 2
        return out

    def edge(initial, c, time):
        out = defaultdict(D, initial)
        for k in range(1, 450):
            initial = {x: p * time / k for x, p in act(initial, c).items()}
            for x, p in initial.items():
                out[x] += p
            if max(map(abs, initial.values())) < D("1e-82"):
                return out
        raise AssertionError("Unresolved matrix exponential")

    def join(first, second):
        out = defaultdict(D)
        for (n, r), p in first.items():
            for (m, s), q in second.items():
                out[n + m, r + s] += (
                    p * q * comb(n, r) * comb(m, s) / comb(n + m, r + s)
                )
        return out

    def root(n, r, c):
        def rising(a, k):
            return prod(a + D(j * c) / 2 for j in range(k))

        return comb(n, r) * rising(v, r) * rising(u, n - r) / rising(u + v, n)

    a, b, c, ab, abc = 1, 3, 5, 4, 2
    tree = {
        "coal": abc,
        "cuts": [],
        "children": [
            {
                "coal": ab,
                "cuts": [],
                "time": t,
                "children": [
                    {"name": "A", "time": t, "coal": a, "cuts": []},
                    {"name": "B", "time": t, "coal": b, "cuts": []},
                ],
            },
            {"name": "C", "time": 2 * t, "coal": c, "cuts": []},
        ],
    }
    total = D(0)
    for i, j, k in product(range(3), range(2), range(2)):
        l = edge({(2, i): D(1)}, a, t)
        r = edge({(1, j): D(1)}, b, t)
        other = edge({(1, k): D(1)}, c, 2 * t)
        arrivals = join(edge(join(l, r), ab, t), other)
        expect = sum(p * root(n, g, abc) for (n, g), p in arrivals.items())
        total += expect
        samples = {
            name: [{"n": m, "counts": [m - red]}]
            for name, m, red in zip("ABC", (2, 1, 1), (i, j, k), strict=True)
        }
        lo, hi = linked.likelihood_bounds(tree, [("1/3", "3/7")], samples)
        assert lo <= F(expect) <= hi
    assert abs(total - 1) < D("1e-75")


def expect_error(fn, phrase):
    try:
        fn()
    except ValueError as exc:
        assert phrase in str(exc), exc
        return
    raise AssertionError(phrase)


def test_selection():
    def tree(cuts):
        return {
            "coal": 2,
            "cuts": cuts,
            "children": [
                {"name": name, "time": "1/5", "coal": 2, "cuts": cuts} for name in "AB"
            ],
        }

    phased = {"A": [{"phased": ["00"]}], "B": [{"phased": ["11"]}]}
    observed = {"A": [{"n": 2, "counts": [1, 1]}], "B": [{"phased": ["--"]}]}
    sample_tree = tree([1])
    # Independent site flips act transitively on the selected phased
    # observations for two chromosomes. The count readout is deterministic.
    for rate in ("1e-9", "1e-200"):
        mutation = [(rate, rate)] * 2
        for samples, expected in [(phased, F(1, 4)), (observed, F(1))]:
            lo, hi = linked.likelihood_bounds(sample_tree, mutation, samples, True)
            assert 0 < lo <= expected <= hi <= 1
            assert hi - lo < F(1, 10**14)
        assert linked.likelihood(sample_tree, mutation, phased, True) == 0.25

    # The unconditional event is smaller than the binary64 range. Its
    # bounds, conditional ratio and posterior can still be computed.
    rare = {"mutation": mutation, "samples": phased}
    lo, hi = linked.likelihood_bounds(sample_tree, **rare)
    assert 0 < lo <= hi < F(1, 10**390)
    expect_error(lambda: linked.likelihood(sample_tree, **rare), "floating-point range")
    candidates = [{"prior": "1e-400", "tree": tree([r])} for r in (0, 1)]
    result = linked.infer(candidates, [dict(rare, variable=True)])
    assert all(abs(row["posterior"] - 0.5) < 1e-14 for row in result)
    assert all(
        isfinite(row["log_likelihood"]) for row in linked.infer(candidates, [rare])
    )
    with patch.object(linked, "MAX_DEGREE", 24):
        expect_error(lambda: linked.likelihood_bounds(sample_tree, **rare), "degree")
    expect_error(
        lambda: linked.as_probability(F(11, 10), F(11, 10)), "Invalid probability"
    )

    # Reversibility gives a closed single-site joint probability on two
    # branches of length 1/5 followed by an exponential root coalescence.
    u, v = D("1e-55"), D("0.75")
    s = u + v
    p = u * v / (s * s) * (1 - (-2 * s / 5).exp() / (1 + s))
    data = {"A": [{"phased": ["0"]}], "B": [{"phased": ["1"]}]}
    lo, hi = linked.likelihood_bounds(tree([]), [(u, v)], data)
    assert lo <= F(p) <= hi
    lo, hi = linked.likelihood_bounds(tree([]), [(u, v)], data, True)
    assert lo <= F(1, 2) <= hi

    # A mask can leave the two observed copies of each variable marker
    # on different subsets of the sampled chromosomes.
    data = {"A": [{"phased": ["00"]}], "B": [{"phased": ["1-", "-1"]}]}
    lo, hi = linked.likelihood_bounds(sample_tree, [("1e-9", "1e-9")] * 2, data, True)
    assert lo <= F(1, 4) <= hi

    # Insufficient calls and observed invariant sites cannot be conditioned.
    for datum, phrase in [
        ({"A": [{"phased": ["00"]}], "B": [{"phased": ["1-"]}]}, "two observations"),
        ({"A": [{"phased": ["00"]}], "B": [{"phased": ["10"]}]}, "pass selection"),
    ]:
        expect_error(
            lambda datum=datum: linked.likelihood(sample_tree, mutation, datum, True),
            phrase,
        )


def run():
    with localcontext(Context(prec=96)):
        snapp_reduction()
        test_selection()


if __name__ == "__main__":
    run()
    print("PASS single-site SNAPP reduction and rare-event enclosures.")
