"""Exact finite network tests for the switch coupling and numerical gap.

Write x = exp(-length). At rational x the Kingman count kernel is rational.
The exact recursion enumerates all distributions over labelled lineages.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod, factorial, exp
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from likelihood import Bits, Cutoff, Network, estimate, relative, poisson


Q = Fraction


def add_mass(out, outcome, weight):
    if weight:
        out[outcome] += weight


def pair(a, b):
    return tuple(sorted((a, b), key=repr))


def forest(trees):
    return tuple(sorted(trees, key=repr))


def one_merge(parts):
    pairs = list(combinations(range(len(parts)), 2))
    result = Counter()
    for i, j in pairs:
        merger = pair(parts[i], parts[j])
        other = [tree for index, tree in enumerate(parts) if index not in (i, j)]
        result[forest([merger, *other])] += Fraction(1, len(pairs))
    return result


def count_kernel(start, end, decay):
    if start == 0:
        return Fraction(int(end == 0))
    if end == 0:
        return Fraction(0)
    rates = [comb(k, 2) for k in range(end, start + 1)]
    leading_rate = prod(rates[1:])
    return leading_rate * sum(
        decay ** rate / prod(other - rate for other in rates if other != rate)
        for rate in rates
    )


def edge_kernel(arriving, decay):
    """When decay is None, merge in the unbounded root population."""
    start = len(arriving)
    if start == 0:
        return Counter({(): Fraction(1)})
    levels = Counter({arriving: Fraction(1)})
    outcomes = Counter()
    for end in range(start, 0, -1):
        if decay is None:
            size_mass = Fraction(int(end == min(start, 1)))
        else:
            size_mass = count_kernel(start, end, decay)
        assert 0 <= size_mass <= 1
        for outcome, weight in levels.items():
            add_mass(outcomes, outcome, weight * size_mass)
        if end >= 2:
            lower = Counter()
            for state, state_mass in levels.items():
                for new, choice_mass in one_merge(state).items():
                    add_mass(lower, new, state_mass * choice_mass)
            levels = lower
    assert sum(outcomes.values()) == 1
    return outcomes


def exact_ms_network(parents, tips, edge_decay, gamma):
    states = Counter({((),) * len(parents): Fraction(1)})
    root = len(parents) - 1
    for node, adults in enumerate(parents[:-1]):
        update = Counter()
        for pending, prior in states.items():
            arriving = forest((*pending[node], *((tips[node],) if node in tips else ())))
            for choices in product(adults, repeat=len(arriving)):
                assignment_mass = Q(1)
                if len(adults) == 2:
                    p = gamma[node]
                    assignment_mass = prod(p if x == adults[0] else 1-p for x in choices)
                assigned = [forest(tree for tree, choice in zip(arriving, choices)
                                   if choice == adult) for adult in adults]
                kernels = [edge_kernel(part, edge_decay[node, adult])
                           for adult, part in zip(adults, assigned)]
                for routed in product(*(kernel.items() for kernel in kernels)):
                    new = list(pending)
                    new[node] = ()
                    for adult, (trees, _) in zip(adults, routed):
                        new[adult] = forest((*new[adult], *trees))
                    add_mass(update, tuple(new), prior * assignment_mass *
                             prod(mass for _, mass in routed))
        states = update
    result = Counter()
    for pending, prior in states.items():
        for terminal, likelihood in edge_kernel(pending[root], None).items():
            final, = terminal
            add_mass(result, final, prior * likelihood)
    assert sum(result.values()) == 1
    return result


def switch_distribution(parents, tips, gamma):
    retics = [node for node, adults in enumerate(parents) if len(adults) == 2]
    result = Counter()
    for settings in product((0, 1), repeat=len(retics)):
        choice = dict(zip(retics, settings))
        descendants = [[] for _ in parents]
        for node, adults in enumerate(parents):
            if node in tips:
                descendants[node].append(tips[node])
            if not descendants[node]:
                continue
            assert len(descendants[node]) <= 2
            lineage = pair(*descendants[node]) if len(descendants[node]) == 2 \
                else descendants[node][0]
            if adults:
                descendants[adults[choice.get(node, 0)]].append(lineage)
            else:
                mass = prod((1-gamma[v] if choice[v] else gamma[v]) for v in retics)
                add_mass(result, lineage, mass)
                assert paths(parents, tips, choice) == clades(lineage)
    assert sum(result.values()) == 1
    return result


def clades(tree):
    if isinstance(tree, str):
        return frozenset([frozenset([tree])])
    sub = clades(tree[0]) | clades(tree[1])
    return sub | {frozenset().union(*sub)}


def paths(parents, tips, choice):
    desc = [set() for _ in parents]
    for v, label in tips.items():
        while True:
            desc[v].add(label)
            if not parents[v]:
                break
            v = parents[v][choice.get(v, 0)]
    return frozenset(frozenset(s) for s in desc if s)


EXAMPLES = [
    (((3,), (4,), (6,), (4, 5), (5,), (6,), ()), dict(enumerate("ABC"))),
    (((3,), (4,), (5,), (4, 5), (6,), (6,), ()), dict(enumerate("ABC"))),
    (((4,), (5,), (6,), (9,), (5, 6), (7,), (8,), (8, 9), (10,), (10,), ()),
     dict(enumerate("ABCD"))),
    (((4,), (4,), (6,), (7,), (5,), (6, 7), (8,), (8,), ()), dict(enumerate("ABCD"))),
    (((2,), (2,), ()), dict(enumerate("AB"))),
]


def exact_cases():
    for parents, tips in EXAMPLES:
        edges = [(v, p) for v, adults in enumerate(parents) for p in adults]
        active = [e for e in edges if e[0] not in tips and len(parents[e[0]]) == 1]
        retics = [v for v, above in enumerate(parents) if len(above) == 2]
        unit = Q(1, 2 ** len(retics))
        length = len(retics) + len(edges) + 3
        ages = [0 if v in tips else (v + 1) * length for v in range(len(parents))]
        assert all(ages[p] - ages[v] >= length for v, p in edges)
        Network(parents, tips, {(v,p): ages[p]-ages[v] for v,p in edges})
        for rates in product([Q(0), Q(1,3), Q(1,2), Q(1)], repeat=len(retics)):
            gamma = dict(zip(retics, rates))
            switched = switch_distribution(parents, tips, gamma)
            fair = all(p == Q(1,2) for p in rates)
            for decays in [
                dict.fromkeys(edges, Q(1)),
                dict.fromkeys(edges, Q(1, 2)),
                dict.fromkeys(edges, Q(1, 16)),
                {e: Q(1,16) if e in active else Q(1) for e in edges},
                {(v, p): Q(1, 2) ** (ages[p] - ages[v]) for v, p in edges},
            ]:
                ms = exact_ms_network(parents, tips, decays, gamma)
                all_trees = set(ms) | set(switched)
                tv = sum(abs(ms[g] - switched[g]) for g in all_trees) / 2
                bound = 1 - prod(1 - x for x in decays.values())
                protected = prod(1 - decays[e] for e in active)
                assert tv <= 1-protected <= bound <= sum(decays.values())
                for g in all_trees:
                    assert ms[g] >= protected * switched[g]
                    assert abs(ms[g] - switched[g]) <= tv
                    if fair and bound <= unit / 8:
                        for estimate in (3*ms[g]/4, 5*ms[g]/4, ms[g]-unit/8, ms[g]+unit/8):
                            assert (estimate > unit / 2) == (switched[g] > 0)
                        for estimate in (ms[g]-unit/8, ms[g]+unit/8):
                            assert round(estimate/unit) == switched[g]/unit


def poisson_checks():
    for a in (Q(0), Q(2,7), Q(1)):
        mass = Q(0)
        for k in range(32):
            trial = Q(1, 2**(k+1))
            accept = (2*a)**k / (2*factorial(k))
            assert 0 <= accept <= 1
            assert trial * accept == a**k / (4*factorial(k))
            mass += trial * accept
        assert abs(float(mass) - exp(float(a))/4) < 1e-15
        bits = Bits(Random(777))
        tally = Counter(poisson(bits,a) for _ in range(12000))
        assert abs(tally[0]/12000-exp(-float(a))) < 0.018
    try:
        poisson(Bits(Random(777), cap=0), Q(1))
        raise AssertionError("a bit request escaped its cap")
    except Cutoff:
        pass


def sampler_checks():
    parents, tips = EXAMPLES[3]
    times = {(v,p): Q(v+1,p+3) for v, above in enumerate(parents) for p in above}
    network = Network(parents, tips, times)
    gamma = {5: Q(2,5)}
    decay = {e: Q(exp(-float(t))).limit_denominator(10**8) for e,t in times.items()}
    reference = exact_ms_network(parents, tips, decay, gamma)
    p = {clades(t): m for t,m in reference.items()}
    bits = Bits(Random(51))
    tally = Counter(network.sample(bits, gamma) for _ in range(18000))
    assert set(tally) <= set(p)
    assert max(abs(tally[t]/18000 - float(m)) for t,m in p.items()) < 0.016
    assert bits.used < 18000 * network.bit_bound(gamma)
    # A star tree and a zero-duration binary refinement have the uniform triplet law.
    tips = dict(enumerate("ABC"))
    for parents in [((3,), (3,), (3,), ()), ((3,), (3,), (4,), (4,), ())]:
        net = Network(parents, tips, {(i,p): 0 for i,a in enumerate(parents) for p in a})
        score = lambda tree: int(frozenset("AB") in tree)
        draws = Bits(Random(74))
        assert abs(sum(score(net.sample(draws, {})) for _ in range(6000))/6000 - 1/3) < 0.025
        joint = estimate(net, [({},score), ({},score)], Q(1,10), Q(1,5), rng=Random(39))
        assert abs(joint-Q(1,9)) < Q(1,10)
        rel = relative(net, [({},score)], Q(3,4), Q(1,4), Q(1,3), rng=Random(5))
        assert abs(rel-Q(1,3)) < Q(1,4)
    # Runtime does not scale with a long edge in coalescent units.
    net = Network(parents, tips, {(i,p): 2**500 for i,a in enumerate(parents) for p in a})
    assert score(net.sample(Bits(Random(76), cap=10000), {})) == 1


def product_and_boundary_checks():
    # A unary root lets a single tip be represented with its unique incoming edge.
    lone = Network(((1,), ()), {0: "A"}, {(0, 1): Q(5, 7)})
    deterministic = frozenset({frozenset("A")})
    assert lone.sample(Bits(Random(6), cap=0), {}) == deterministic
    assert estimate(lone, [({}, lambda t: int(t == deterministic))], Q(1, 5), Q(1, 8)) == 1
    # A finite ancestral stem followed by an unbounded population keeps the star law.
    star = Network(((3,), (3,), (3,), (4,), ()), dict(enumerate("ABC")),
                   {(0, 3): 0, (1, 3): 0, (2, 3): 0, (3, 4): Q(7, 5)})
    draws = Bits(Random(50))
    tally = Counter(next(c for c in star.sample(draws, {}) if len(c) == 2)
                    for _ in range(6000))
    assert set(tally) == set(map(frozenset, ("AB", "BC", "AC")))
    assert max(abs(n / 6000 - 1/3) for n in tally.values()) < 0.025
    parents, tips = EXAMPLES[1]
    edges = {(v, p) for v, above in enumerate(parents) for p in above}
    net = Network(parents, tips, dict.fromkeys(edges, Q(1)))
    loci = [({3: Q(1)}, lambda t: Q(1, 2)), ({3: Q(0)}, lambda t: Q(2, 3))]
    assert estimate(net, loci, Q(1, 5), Q(1, 3), rng=Random(1)) == Q(1, 3)
    assert relative(net, loci, Q(4, 5), Q(1, 2), Q(1, 2), rng=Random(2)) == Q(1, 3)
    assert estimate(net, [], Q(1, 5), Q(1, 3)) == 1
    assert relative(net, [], Q(1, 5), Q(1, 3), Q(1)) == 1
    # Drawing only ones keeps the Poisson proposal open until the budget expires.
    class Ones:
        def getrandbits(self, width):
            return (1 << width) - 1
    assert estimate(net, loci, Q(9, 10), Q(9, 10), rng=Ones()) == 0
    for gamma in ({}, {3: Q(3, 2)}, {3: 0.5}):
        try:
            net.sample(Bits(Random(1)), gamma)
            raise AssertionError("invalid inheritance accepted")
        except (TypeError, ValueError):
            pass


def concentration_checks():
    for s in [1, 5, 25, 80]:
        for p in [Q(0), Q(1, 10), Q(2, 5), Q(3, 4), Q(1)]:
            weights = [comb(s,j) * p**j * (1-p)**(s-j) for j in range(s+1)]
            assert sum(weights) == 1
            for z in [Q(1, 5), Q(1, 3), Q(2, 3)]:
                def tail(d):
                    return sum(w for j, w in enumerate(weights) if abs(Q(j,s)-p) > d)
                assert tail(z) <= 2*exp(-2*s*z*z)
                assert tail(z*p) <= 2*exp(-s*p*z*z/(2+z))
    for l in range(1, 8):
        for z in (Q(1, 17), Q(7, 8)):
            a = z/(2*l)
            assert 1-z <= (1-a)**l <= (1+a)**l <= 1+z


if __name__ == "__main__":
    exact_cases()
    concentration_checks()
    poisson_checks()
    sampler_checks()
    product_and_boundary_checks()
    print("Exact switch, count, MSNC, concentration and seeded sampler checks passed.")
