"""Independent DNA, coalescent, random-effects and interval checks.

The reference chain runs backwards in nucleotide space. It sums coalescent
histories by Poisson uniformization in each finite population epoch and by
the embedded jump chain in the infinite root population. It uses the input
types but no character transforms, routing helpers or spectral formulas.
"""

from __future__ import annotations

from collections import defaultdict
from copy import deepcopy
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import exp, factorial, isclose, prod
from pathlib import Path
from random import Random

from likelihood_wrapper import quadrature
from msci import analyze, exp_minus, read_json
from msci_exact import active_profile, integrate, likelihood
from msci_model import Law, Locus, Mixture, Network, parse

DATA = read_json(Path(__file__).with_name("loci.json").read_text())
SYMBOLS = "ACGT"


def backward(network, locus, probabilities):
    """Finite state reference for tiny alignments at fixed pulse probabilities."""
    length = len(locus.dna[0])
    speed = float(locus.mutation)
    mass = {tuple(zip(locus.populations, locus.dna, strict=True)): 1.0}

    def transitions(state, rates, clock=None):
        # Mutation is reversible with the uniform distribution. At a merger
        # only identical site words can represent the same ancestral sequence.
        edges = defaultdict(float)
        total = 0.0
        for i, (pop, word) in enumerate(state):
            for j, letter in enumerate(word):
                for base in SYMBOLS:
                    if letter == base:
                        continue
                    repl = (pop, word[:j] + base + word[j + 1 :])
                    edges[state[:i] + (repl,) + state[i + 1 :]] += speed / 3
                    total += speed / 3
        for i, j in combinations(range(len(state)), 2):
            if state[i][0] == state[j][0]:
                rate = float(rates[state[i][0]])
                total += rate
                if state[i] == state[j]:
                    edges[state[:j] + state[j + 1 :]] += rate
        if clock is None:
            clock = total
        else:
            assert total <= clock + 1e-12
            edges[state] += max(0.0, clock - total)
        return [(dest, rate / clock) for dest, rate in edges.items() if rate]

    def step(density, kernel):
        nxt = defaultdict(float)
        for state, p in density.items():
            for dest, q in kernel(state):
                nxt[dest] += p * q
        return nxt

    n = len(locus.dna)
    for epoch in network.epochs:
        q = n * length * speed + n * (n - 1) * float(max(epoch.rates.values())) / 2
        mean = q * float(epoch.duration)
        assert mean < 100
        kernel = cache(
            lambda state, rates=epoch.rates, clock=q: transitions(state, rates, clock)
        )
        acc = defaultdict(float)
        w = exp(-mean)
        for jump in range(1000):
            for state, p in mass.items():
                acc[state] += p * w
            if jump > mean and w < 1e-17:
                break
            mass = step(mass, kernel)
            w *= mean / (jump + 1)
        else:
            raise AssertionError("Reference Poisson series did not converge")
        mass = defaultdict(float)
        for state, p in acc.items():
            # Apply parent choices recursively in the original lineage order.
            stack = [((), p)]
            for pop, word in state:
                rule = epoch.parents[pop]
                if rule.pulse is None:
                    stack = [
                        (prefix + ((rule.left, word),), val) for prefix, val in stack
                    ]
                else:
                    left = float(probabilities[rule.pulse])
                    stack = [
                        (prefix + ((dest, word),), val * weight)
                        for prefix, val in stack
                        for dest, weight in ((rule.left, left), (rule.right, 1 - left))
                        if weight
                    ]
            for key, val in stack:
                mass[key] += val

    kernel = cache(lambda state: transitions(state, {network.root: network.root_rate}))
    answer = 0.0
    for _ in range(2000):
        transient = {}
        for state, p in mass.items():
            if len(state) == 1:
                answer += p / 4**length
            else:
                transient[state] = p
        if sum(transient.values()) < 1e-15:
            return answer
        mass = step(transient, kernel)
    raise AssertionError("Reference root chain did not converge")


def as_float(series):
    return sum(float(c) * exp(-float(u)) for u, c in series.items())


def point(*probabilities):
    return Mixture(((Q(1), tuple(Law.parse(p) for p in probabilities)),))


def test_chain():
    network = Network.parse(DATA["network"])
    for pops, words, speed in [
        ("ACC", ("A", "G", "G"), Q(1)),
        ("CCC", ("A", "T", "C"), Q(2, 3)),
        ("CC", ("CC", "GT"), Q(3, 4)),
        ("AC", ("A", "A"), Q(3, 2)),
        ("BC", ("C", "G"), Q(1, 2)),
    ]:
        locus = Locus("s", "x", tuple(pops), words, speed)
        terms = likelihood(network, locus)
        for p in (Q(0), Q(1, 3), Q(1)):
            reference = backward(network, locus, [p])
            value = as_float(integrate(terms, point(p)))
            assert isclose(reference, value, rel_tol=1e-12, abs_tol=5e-15), (
                p,
                locus,
                reference,
                value,
            )
    locus = Locus("s", "x", tuple("ACC"), ("T", "A", "C"), Q(1))
    uniform = Mixture(((Q(1), (Law.parse({"beta": [1, 1]}),)),))
    result = integrate(likelihood(network, locus), uniform)
    by_nodes = sum(
        float(w) * backward(network, locus, [p])
        for p, w in quadrature(Q(1, 2), Q(1, 3), strictly_interior=True)
    )
    assert isclose(as_float(result), by_nodes, rel_tol=1e-12)
    # Total probability cancels every nonconstant exponential exactly.
    sums = defaultdict(Q)
    for words in product(SYMBOLS, repeat=3):
        locus = Locus("s", "x", tuple("ACC"), words, Q(1))
        for t, v in integrate(likelihood(network, locus), uniform).items():
            sums[t] += v
    assert {u: v for u, v in sums.items() if v} == {Q(0): Q(1)}


def test_panmixia():
    network = Network.parse({"epochs": [], "root": "Z", "root_theta": "7/3"})
    for n in (1, 2, 5, 10):
        for same in (0, n // 2, n):
            x = "A" * n
            y = "A" * same + "C" * (n - same)
            speed = Q(4, 5)
            # Conditional on T, the pattern probability is
            # (1+3z)^same (1-z)^(n-same) / 16^n, z=exp(-8*speed*T/3).
            poly = [1]
            for i in range(n):
                slope = 3 if i < same else -1
                poly = [
                    a + slope * b for a, b in zip(poly + [0], [0] + poly, strict=True)
                ]
            rate = network.root_rate
            expected = (
                sum(c * rate / (rate + k * 8 * speed / 3) for k, c in enumerate(poly))
                / 16**n
            )
            locus = Locus("pair", "x", ("Z",) * 2, (x, y), speed)
            assert integrate(likelihood(network, locus), point()) == {Q(0): expected}
    neutral = Locus("single", "x", ("Z",), ("ACGTA",), Q(1))
    assert integrate(likelihood(network, neutral), point()) == {Q(0): Q(1, 4**5)}


def test_interacting_pulses():
    first = {"id": "X", "left": "L", "right": "R"}
    second = {"id": "Y", "left": "L", "right": "R"}
    joint = Network.parse(
        {
            "epochs": [
                {
                    "duration": "1/10",
                    "theta": {"A": 1, "B": 2},
                    "parents": {"A": first, "B": second},
                },
                {
                    "duration": "1/2",
                    "theta": {"L": "1/2", "R": "1/2"},
                    "parents": {"L": "Z", "R": "Z"},
                },
            ],
            "root": "Z",
            "root_theta": 1,
        }
    )
    locus = Locus("s", "x", tuple("AB"), ("A", "A"), Q(1))
    terms = likelihood(joint, locus)
    fixed = point("1/3", "4/5")
    assert isclose(
        as_float(integrate(terms, fixed)),
        backward(joint, locus, [Q(1, 3), Q(4, 5)]),
        rel_tol=1e-12,
    )

    def correlated(bit):
        return Mixture.parse(
            [
                {"weight": "1/2", "pulses": {"X": 0, "Y": bit}},
                {"weight": "1/2", "pulses": {"X": 1, "Y": 1 - bit}},
            ],
            joint.pulses,
        )

    corr, anti = (as_float(integrate(terms, correlated(i))) for i in (0, 1))
    mid = as_float(integrate(terms, point("1/2", "1/2")))
    assert corr > mid > anti and isclose((corr + anti) / 2, mid, rel_tol=1e-12)
    serial = Network.parse(
        {
            "epochs": [
                {
                    "duration": 0,
                    "theta": {"C": 1, "A": 1},
                    "parents": {"C": first, "A": "R"},
                },
                {
                    "duration": "1/8",
                    "theta": {"L": 1, "R": "2/3"},
                    "parents": {"L": {"id": "Y", "left": "S", "right": "T"}, "R": "S"},
                },
                {
                    "duration": "1/5",
                    "theta": {"S": "1/3", "T": 1},
                    "parents": {"S": "Z", "T": "Z"},
                },
            ],
            "root": "Z",
            "root_theta": 1,
        }
    )
    locus = Locus("s", "x", tuple("CCA"), ("A", "C", "C"), Q(3, 4))
    terms = likelihood(serial, locus)
    for p, q in ((0, 1), (1, 0), ("1/3", "4/5")):
        assert isclose(
            as_float(integrate(terms, point(p, q))),
            backward(serial, locus, [Q(p), Q(q)]),
            rel_tol=1e-12,
        )
    only_a = Locus("s", "x", ("A", "A"), ("A", "T"), Q(1))
    unused = likelihood(serial, only_a)
    assert all(a == b == 0 for counts, t in unused for a, b in counts)


def test_design():
    def law(x, y, w):
        return Mixture(((w, (Law(fixed=x),)), (1 - w, (Law(fixed=y),))))

    A = law(Q(1, 4), Q(3, 4), Q(1, 2))
    B = law(Q(1, 8), Q(2, 3), Q(4, 13))
    assert A.mixed(((3, 0),)) - B.mixed(((3, 0),)) == Q(5, 384)
    raw = deepcopy(DATA["network"])
    raw["epochs"][1]["theta"]["L"] = "3/16"
    raw["epochs"][1]["duration"] = 6
    network = Network.parse(raw)
    for k in range(1, 5):
        locus = Locus("s", "x", tuple("C" * k + "A"), ("A" * k,) * (k + 1), Q(1))
        # At site i only hybrid i and the donor have the same nonzero mode.
        # The bit count on a block without the donor gives its activity.
        series = active_profile(
            network, locus, tuple(b.bit_count() for b in range(1 << k))
        )
        leading = sum(
            float(c) * (-1) ** b * exp(-float(t))
            for (((a, b),), t), c in series.items()
            if a + b == k
        )
        assert leading > 0 and all(a + b <= k for (((a, b),), t) in series)
        left = integrate(series, A)
        right = integrate(series, B)
        if k < 3:
            assert left == right
        elif k == 3:
            assert isclose(
                as_float(left) - as_float(right), leading * 5 / 384, rel_tol=1e-10
            )
        if k <= 2:
            exact = likelihood(network, locus)
            assert integrate(exact, A) == integrate(exact, B)


def dec(q):
    return D(q.numerator) / D(q.denominator)


def contains(pair, x):
    lo, hi = map(D, pair)
    assert lo <= x <= hi, (lo, x, hi)
    assert hi - lo <= D("2e-17"), (lo, hi)


def test_posterior():
    # Independent formula from the coalescence time of a donor and a hybrid.
    # The columns belong to separate loci. The latent effects are redrawn.
    data = deepcopy(DATA)
    data["loci"] = [
        {"name": key, "stratum": stratum, "populations": ["A", "C"], "dna": list(word)}
        for key, stratum, word in (
            ("a", "neutral", "AA"),
            ("b", "neutral", "AC"),
            ("c", "barrier", "AA"),
        )
    ]
    result = analyze(data, digits=18, include_terms=True)
    assert result["pulse_order"] == ("H",)
    s = D(8) / 3
    tau = D(1) / 20
    delta = D(3) / 4
    rate = D(4)
    # The left arm and root have equal pair rates.
    left = (-s * tau).exp() * rate / (rate + s)
    right = (-s * (tau + delta)).exp() * rate / (rate + s)
    numerators = {}
    for name in ("fixed", "variable", "barrier"):
        for key in "abc":
            slope = 3 if key != "b" else -1
            for j in (0, 1, 2):

                def prior_moment(k, model=name, index=key):
                    if model == "fixed":
                        return D(1) / 2**k
                    b = 7 if model == "barrier" and index == "c" else 1
                    return D(factorial(k) * factorial(b)) / factorial(k + b)

                numerators[name, key, j] = (
                    (1 + slope * right) * prior_moment(j)
                    + slope * (left - right) * prior_moment(j + 1)
                ) / 16
    products = {
        name: prod(numerators[name, key, 0] for key in "abc")
        for name in result["models"]
    }
    total = sum(products.values())
    contains(result["evidence"], total / 3)
    for name, p in products.items():
        contains(result["models"][name]["likelihood"], p)
        contains(result["models"][name]["posterior"], p / total)
    for key, row in result["loci"].items():
        for name in products:
            contains(row["likelihoods"][name], numerators[name, key, 0])
        post = row["posterior"]["H"]
        mean, second = (
            sum(
                products[m] * numerators[m, key, j] / numerators[m, key, 0]
                for m in products
            )
            / total
            for j in (1, 2)
        )
        contains(post["mean"], mean)
        contains(post["second"], second)
        contains(post["variance"], second - mean**2)
        assert row["terms"]
    no_pulse = deepcopy(data)
    no_pulse["network"] = {"root": "Z", "root_theta": 1, "epochs": []}
    no_pulse["loci"] = [
        {"name": "z", "stratum": "none", "populations": ["Z"], "dna": ["AAA"]}
    ]
    no_pulse["models"] = [
        {"name": "base", "prior": 1, "strata": {"none": [{"weight": 1, "pulses": {}}]}}
    ]
    result = analyze(no_pulse, digits=18)
    contains(result["evidence"], D(1) / 64)
    assert not result["loci"]["z"]["posterior"]
    sample = analyze(DATA, digits=16)
    posterior = [
        D(sample["models"][key]["posterior"][0])
        for key in ("fixed", "variable", "barrier")
    ]
    means = [
        D(sample["loci"][key]["posterior"]["H"]["mean"][0])
        for key in ("west", "east", "island")
    ]
    assert posterior[0] < posterior[1] < posterior[2]
    assert means[0] > means[1] > means[2]


def test_arithmetic():
    for alpha, beta, a, b in product(range(1, 5), range(1, 5), range(7), range(7)):
        ratio = Q(
            factorial(alpha + a - 1)
            * factorial(beta + b - 1)
            * factorial(alpha + beta - 1),
            factorial(alpha - 1)
            * factorial(beta - 1)
            * factorial(alpha + beta + a + b - 1),
        )
        assert Law.parse({"beta": [alpha, beta]}).mixed(a, b) == ratio
    half = Law.parse({"beta": ["1/2", "1/2"]})
    assert half.mixed(2, 0) == Q(3, 8) and half.mixed(1, 1) == Q(1, 8)
    rng = Random(2020)
    for x in [Q(0), Q(1), Q(1000), Q(1, 10**40)] + [
        Q(rng.randint(0, 1000), rng.randint(1, 2000)) for _ in range(500)
    ]:
        z = exp_minus(x, 28)
        assert dec(z.lo) <= (-dec(x)).exp() <= dec(z.hi)
        assert z.hi - z.lo <= Q(1, 10**28)


def test_rejection():
    for path, value in [
        (("network", "epochs", 0, "duration"), -1),
        (("network", "epochs", 1, "parents", "L"), "absent"),
        (("network", "epochs", 0, "parents", "C", "left"), "R"),
        (("network", "root_theta"), 0),
        (("network", "epochs", 0, "theta", "A"), True),
        (("loci", 0, "populations", 1), "missing"),
        (("loci", 0, "dna", 2), "A-N"),
        (("loci", 0, "dna", 2), "AC"),
        (("loci", 0, "mutation"), 0),
        (("loci", 0, "name"), "east"),
        (("models", 0, "strata", "neutral", 0, "pulses", "H"), 2),
        (("models", 0, "strata", "neutral", 0, "pulses", "H"), {"beta": [1, 0]}),
        (("models", 0, "strata", "neutral", 0, "weight"), "1/2"),
        (("models", 0, "prior"), "1/5"),
        (("models", 1, "name"), "fixed"),
    ]:
        data = deepcopy(DATA)
        node = data
        for key in path[:-1]:
            node = node[key]
        node[path[-1]] = value
        try:
            parse(data)
        except (ValueError, TypeError):
            continue
        raise AssertionError(path)
    try:
        read_json('{"a":1,"a":2}')
    except ValueError:
        return
    raise AssertionError("Repeated key accepted")


if __name__ == "__main__":
    test_chain()
    test_panmixia()
    test_interacting_pulses()
    test_design()
    with localcontext() as ctx:
        ctx.prec = 85
        test_arithmetic()
        test_posterior()
    test_rejection()
    print(
        "Direct DNA chain, exact reductions, sequence design and posterior enclosures passed."
    )
