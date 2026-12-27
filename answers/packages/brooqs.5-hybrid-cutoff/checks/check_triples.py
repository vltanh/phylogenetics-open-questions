"""Check conditional formulas and order-free recovery on parental trees and iid loci."""

from itertools import combinations
from math import exp, expm1
from random import Random

from cutoff import pair
from triples import evidence, paths, scan
from verify import lowest_ancestor_ages, parental_trees, simulate_tree


def expected(cycle, hybrid, entry):
    """Read the ordinary source-to-hybrid paths from the input cycle."""
    labels = list(cycle)
    if isinstance(entry, tuple):
        start = labels.index(entry[0]) + 1
        labels.insert(start, None)
        root = set()
    else:
        start = labels.index(entry)
        root = {entry}
    route = labels[start+1:] + labels[:start]
    h = route.index(hybrid)
    return {hybrid}, root, (route[:h], route[:h:-1])


def compare(labels, result, truth):
    h, root, routes = truth
    assert result == (h, root, {edge for path in routes for edge in combinations(path, 2)})
    assert paths(labels, result) in (routes, routes[::-1])


def population(labels, matrices, gamma, rate, scale):
    """Integrate the cherry and score moments for independent exponential waits.

    The pair rate is constant. A unit clock and the score 1-exp(-time/scale)
    give a closed Laplace transform for the last merger.
    """
    rows = {}
    margins = []
    for triple in combinations(labels, 3):
        pairs = [pair(*(x for x in triple if x != k)) for k in triple]
        p, w = [0.] * 3, [0.] * 3
        histories = []
        for matrix, weight in zip(matrices, (gamma, 1-gamma)):
            joins = [matrix[key] for key in pairs]
            i = joins.index(min(joins))
            start = max(joins)
            assert joins.count(start) == 2
            early = -expm1(-rate * (start - joins[i]))
            laplace = exp(-start / scale) * rate / (rate + 1/scale)
            u = 1 - laplace
            g = 1 - laplace * 3*rate / (3*rate + 1/scale)
            for k in range(3):
                p[k] += weight * ((1-early)/3 + early*(i == k))
                w[k] += weight * ((1-early)*g/3 + early*u*(i == k))
            histories.append((i, weight * early, u))
        (i, a, u), (j, b, v) = histories
        if i != j:
            margins.append(min(a, b)/4)
            if u != v:
                margins.append(a*b*abs(v-u)/16)
        rows[triple] = (p, w)
    return rows, min(margins)


def changing_clocks(labels, matrices, source):
    """Integrate over a rate change at the source and a random locus clock.

    Work in cumulative pair hazard. The last wait starts with either two
    lineages or three. In hazard units the respective laws are Exp(1)
    and Exp(3) + Exp(1), with independent summands.
    """
    low, high = 0.4, 2.3
    break_hazard = low*source

    def hazard(t):
        return low*min(t, source) + high*max(0, t-source)

    def expected_score(j, rate):
        def by_clock(x, y):
            k = max(0, break_hazard-j)
            initial = x*min(j, break_hazard) + y*max(0, j-break_hazard)
            lower = rate*(-expm1(-(rate+x)*k))/(rate+x)
            upper = exp(-(rate+x)*k)*rate/(rate+y)
            return 1-exp(-initial)*(lower+upper)
        # The score is 1-exp(-Y), with slopes measured per unit pair hazard.
        return 0.4*by_clock(0.01, 0.7) + 0.6*by_clock(0.06, 0.02)

    result = {}
    for triple in combinations(labels, 3):
        P, U = [0.]*3, [0.]*3
        for tree, prob in zip(matrices, (0.33, 0.67)):
            times = [hazard(tree[pair(*(x for x in triple if x != v))]) for v in triple]
            first, last = min(times), max(times)
            early = -expm1(first-last)
            u = expected_score(last, 1)
            g = (3*u-expected_score(last, 3))/2
            assert 0 < u < g < 1
            for k, age in enumerate(times):
                P[k] += prob*((1-early)/3 + early*(age == first))
                U[k] += prob*((1-early)*g/3 + early*u*(age == first))
        result[triple] = P, U
    return result


def check_population():
    rng = Random(90683)
    for n in range(4, 10):
        labels = list(range(n))
        cycle = labels.copy()
        rng.shuffle(cycle)
        for h in cycle:
            entries = [a for a in cycle if a != h]
            entries += [(a, b) for a, b in zip(cycle, cycle[1:]+cycle[:1])]
            for entry in entries:
                truth = expected(cycle, h, entry)
                ages, trees = parental_trees(cycle, h, entry, n)
                matrices = [lowest_ancestor_ages(cycle, ages, tree) for tree in trees]
                source = ages[n] if isinstance(entry, tuple) else ages[entry]
                rows = changing_clocks(labels, matrices, source)
                compare(labels, scan(labels, rows, 1e-10), truth)
                if truth[1]:
                    down = [v for v in labels if v not in truth[1]]
                    local = {q: row for q, row in rows.items() if truth[1].isdisjoint(q)}
                    compare(down, scan(down, local, 1e-10), (truth[0], set(), truth[2]))
                for gamma in (0.13, 0.5, 0.71):
                    rng.shuffle(labels)
                    moments, margin = population(labels, matrices, gamma, 0.9, 15)
                    eta = margin * 0.99
                    compare(labels, scan(labels, moments, eta), truth)
                    for rows in moments.values():
                        for row in rows:
                            for k in range(3):
                                row[k] = max(0, min(1, row[k] + 0.99*rng.choice((-eta, eta))))
                    compare(labels, scan(labels, moments, eta), truth)
    labels = [0, 1, 2]
    equal = {(0, 1, 2): ([0.2, 0.4, 0.4], [0.1, 0.3, 0.3])}
    assert scan(labels, equal, 0) == ({0}, set(), set())
    assert scan(labels, equal, 0.1) == (set(), set(labels), set())


def noisy_rows(cycle, ages, trees, rng, loci, budget):
    for k in range(loci):
        true = simulate_tree(cycle, ages, rng.choice(trees), rng, 3)
        multiplier = rng.expovariate(1)
        if k < budget:
            yield dict.fromkeys(true, 0)
        else:
            yield {key: multiplier * value for key, value in true.items()}


def check_endpoint_ambiguity():
    cycle = [0, 1, 2, 3]
    profiles = []
    for entry in [(0, 1), 1]:
        truth = expected(cycle, 0, entry)
        ages, trees = parental_trees(cycle, 0, entry, 0)
        ages[2], ages[3] = 6, 2
        if entry == 1:
            ages[1], ages[5] = 8, 10
        else:
            ages[4], ages[1] = 400, 10
        for tree in trees:
            assert all(ages[u] > ages[v] for v, u in tree.items())
        matrices = [lowest_ancestor_ages(cycle, ages, tree) for tree in trees]
        profiles.append({e: min(M[e] for M in matrices) for e in matrices[0]})
        rows, margin = population(cycle, matrices, 0.5, 1, 8)
        compare(cycle, scan(cycle, rows, margin/2), truth)
    assert profiles[0] == profiles[1]


def check_sampling():
    cycle = [0, 1, 2, 3]
    labels = [3, 2, 0, 1]
    rng = Random(289011)
    for entry in [(1, 2), 1, 2, (0, 1)]:
        truth = expected(cycle, 0, entry)
        ages, trees = parental_trees(cycle, 0, entry, 0)
        if isinstance(entry, tuple):
            ages[len(cycle)] = 400
        else:
            ages[entry] = 400
            ages[len(cycle)+1] = 800
        for route in truth[2]:
            for i, label in enumerate(route):
                ages[label] = (10 if len(route) == 3 else 6) - 4*i
        loci, budget = 72000, 72
        rows = noisy_rows(cycle, ages, trees, rng, loci, budget)
        moments = evidence(labels, rows, scale=50)
        result = scan(labels, moments, eta=0.009)
        compare(labels, result, truth)
        print(f"Source {entry!r}, H={next(iter(result[0]))}, "
              f"root side={sorted(result[1])}, paths={paths(labels, result)}")


if __name__ == "__main__":
    check_population()
    check_endpoint_ambiguity()
    check_sampling()
    print("Verified triple scan on parental distributions and contaminated clock samples.")
