"""Exact epoch checks and a reproducible experiment with unobserved true trees."""

from fractions import Fraction as F
from itertools import combinations, product
from math import exp, isclose, log, log1p
from random import Random

from infer import Network, PAIRS, admissible_rate, extract, infer, pair_value, point, signature
from whole import metropolis, probability, truncate


def topologies(leaves):
    if len(leaves) == 1:
        yield leaves[0]
        return
    for size in range(len(leaves)-1):
        for tail in combinations(leaves[1:], size):
            left = (leaves[0], *tail)
            right = tuple(l for l in leaves if l not in left)
            for a, b in product(topologies(left), topologies(right)):
                yield "*", a, b


def exact():
    args = dict(hybrid=0, root=5, left=3, right=4, join=1, share="3/5", divisor=2)
    tips = ("A0", "B0", "C0")
    # A single hybrid lineage draws a parental tree before any possible merger.
    trios = [("*", ("*", a, b), c) for (a, b), c in zip(PAIRS[:3], tips)]
    probs = [probability(t, tips, k=0, **args) for t in trios]
    assert probs == [F(7, 60), F(17, 30), F(19, 60)]
    alternative = args | dict(join=2)
    assert [probability(t, tips, k=3, **alternative) for t in trios] == probs
    for shift in (0, 1, 3):
        for tr, truth in zip(trios, probs):
            _, (_, a, b), c = tr
            bins = [0, 1, 2, ">"]
            assert sum(probability((i, (j, a, b), c), tips, k=shift,
                                   overflow=2, **args) for i, j in product(bins, repeat=2)) == truth

    def cdf(t, meet):
        return 1-F(1, 2**max(0, t-meet))

    for shift in range(7):
        t = shift*2
        for i, (a, b) in enumerate(PAIRS):
            got = probability((0, a, b), (a, b), k=shift, **args)
            if i == 0:
                want = cdf(t, 5)
            elif i in (1, 2):
                p = F(3 if i == 1 else 2, 5)
                want = p*cdf(t, 2+i) + (1-p)*cdf(t, 5)
            elif i == 3:
                want = cdf(t, 0)-F(12, 25)*F(1, 2)*(cdf(t, 1)-cdf(t, 5))
            else:
                want = cdf(t, 0)
            assert got == want
    all_tips = tuple(x+y for x in "ABC" for y in "01")
    assert sum(probability(t, all_tips, k=0, **args) for t in topologies(all_tips)) == 1
    twin = (0, "A0", "A1")
    assert probability(twin, PAIRS[3], k=1, **args) != probability(twin, PAIRS[3], k=1, **alternative)
    zero = (0, (0, "A0", "B0"), "C0")
    assert probability(zero, tips, k=0, **args) == 0
    assert probability(zero, tips, k=3, **args) > 0
    options = [("1/3", "1/3", args), ("2/3", "1/4", alternative)]
    tests = [(zero, tips), (twin, PAIRS[3])]
    p, bound = truncate(tests, options, 12)
    q, rest = truncate(tests, options, 32)
    assert 0 < rest < bound < F(1, 20)
    assert abs(p[0]-q[0]) <= bound
    matrix = metropolis(p, [[F(1, 3), F(2, 3)], [F(3, 4), F(1, 4)]])
    for j in range(2):
        assert sum(matrix[j]) == 1 and min(matrix[j]) >= 0
        assert sum(p[i]*matrix[i][j] for i in range(2)) == p[j]
    return float(p[0]), float(bound)


def observed_means(p, rho, d):
    """Direct integration of reported scores, summing the infinite tail analytically."""
    def score(t, s, further):
        beta = p.compression
        # s=None is the atom at age zero.
        attenuation = 1 if s is None else 1-1/(1+s*beta)
        total, k = 0.0, 0
        while beta*t > (k+further)*d:
            if s is not None:
                total += (1-rho)*rho**k*exp(-s*(beta*t-(k+further)*d)) / (1+s*beta)
            k += 1
        excess = exp(t-(k+further)*d/beta)
        return total + rho**k*(1-attenuation*excess*(1-rho)/(1-rho*exp(-d/beta)))

    means = []
    for step in (0, 1):
        col = [pair_value(p, 0, lambda t: score(t, None, step))]
        for i in range(6):
            for s in (1, 2):
                col.append(pair_value(p, i, lambda t: score(t, s, step)))
        means.append(col)
    return means


def inversion():
    for h, g, beta, rho in product(range(3), (0.3, 0.7), (0.35, 0.85), (0.25, 0.6)):
        p = Network(h, 2.1, 0.8, 1.25, 0.27, g, beta)
        a, b = observed_means(p, rho, 0.6)
        assert 0 < a[0] < b[0] and abs(a[0]/b[0]-rho) < 1e-12
        for m, x, y in zip(signature(p), a, b):
            assert abs((x-rho*y)/(1-rho)-m) < 1e-12
        lo, hi = admissible_rate((a, b), p, 1e-12)
        assert lo <= rho <= hi
        wrong = Network((h+1) % 3, p.root, p.left, p.right, p.join, p.share, p.compression)
        assert admissible_rate((a, b), wrong, 1e-12) is None
        result = point((a, b))
        for key, value in vars(p).items():
            assert isclose(value, result["network"][key], abs_tol=2e-10)


def simulate(params, rho, d, random):
    """Draw a whole Kingman genealogy and share the shift across all internal ages."""
    h = params.hybrid
    samples = [[name+"0", name+"1"] for name in "ABC"]

    def population(lineages, t, stop):
        while len(lineages) > 1:
            size = len(lineages)
            t += random.expovariate(size*(size-1)/2)
            if t >= stop:
                break
            left = lineages.pop(random.randrange(size))
            right = lineages.pop(random.randrange(size-1))
            lineages.append((t, left, right))
        return lineages

    lineage = population(samples[h], 0, params.join)
    groups = [], []
    for v in lineage:
        groups[0 if random.random() < params.share else 1].append(v)
    survivors = []
    for group, i, age in zip(groups, ((h+2) % 3, (h+1) % 3), (params.left, params.right)):
        pop = population(group, params.join, age) + population(samples[i], 0, age)
        survivors.extend(population(pop, age, params.root))
    tree, = population(survivors, params.root, float("inf"))
    k = int(log1p(-random.random()) / log(rho))

    def measure(node):
        if isinstance(node, str):
            return node
        age, a, b = node
        estimate = max(0.0, params.compression*age-k*d)
        assert estimate < age
        return estimate, measure(a), measure(b)

    return measure(tree)


def experiment(size=20000):
    p = Network(1, 2.4, 0.6, 0.9, 0.2, 0.48, 0.72)
    rho, d = 0.42, 0.6
    random = Random(28497)
    rows = [extract(simulate(p, rho, d, random)) for _ in range(size)]
    assert min(x[0] for x in rows) == 0
    alternatives = [p, Network(2, p.root, p.left, p.right, p.join, p.share, p.compression)]
    output = infer({"step": d, "ages": rows, "candidates": list(map(vars, alternatives))})
    truth = observed_means(p, rho, d)
    error = max(abs(a-b) for x, y in zip(truth, output["scores"]) for a, b in zip(x, y))
    assert error <= output["radius"]
    good, bad = output["candidate_fits"]
    lo, hi = good["rho_interval"]
    assert lo <= rho <= hi and bad["rho_interval"] is None
    return output, error


if __name__ == "__main__":
    mass, limit = exact()
    print("Exact posterior approximation", mass, "error bound", limit)
    inversion()
    output, error = experiment()
    print("Uniform score error", error, "radius", output["radius"])
    print("Candidate fits", output["candidate_fits"])
    print("Point diagnostic", output.get("point") or output["reason"])
    print("Whole-tree probabilities, inverse estimates and confidence tests passed.")
