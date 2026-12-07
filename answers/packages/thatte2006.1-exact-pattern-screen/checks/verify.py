"""Independent finite enumeration of pair and small star TKF patterns."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial
from random import Random

from screen import (IndelBranch, LazyUniform, feasible, emission_cap, pair_mass, pattern_caps,
                    project_two, screened_decision, unit_neighbors, unit_step)


def allocations(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for remaining in allocations(total - first, parts - 1):
            yield (first,) + remaining


def direct_pair(n, m, branch):
    """Enumerate all before/after-descendant allocations at each mortal link."""
    values = Counter()
    c = branch.growth
    for sizes in allocations(m, n + 1):
        for statuses in product((False, True), repeat=n):
            probability = (1 - branch.rho) * branch.rho ** n * (1 - c) * c ** sizes[0]
            matched = []
            j = sizes[0]
            for i, (size, alive) in enumerate(zip(sizes[1:], statuses)):
                if not size:
                    probability *= 0 if alive else branch.empty_dead
                elif alive:
                    probability *= branch.survival * (1 - c) * c ** (size - 1)
                    matched.append((i, j))
                else:
                    probability *= branch.dead_nonempty * (1 - c) * c ** (size - 1)
                j += size
            values[tuple(matched)] += probability
    return values


def partitions(items):
    if not items:
        yield ()
        return
    i, *rest = items
    for p in partitions(rest):
        yield ((i,), *p)
        for j, part in enumerate(p):
            yield (*p[:j], (i, *part), *p[j + 1:])


def closed_star(groups, branches):
    """Exact unlabeled-root carrier sum when each extant leaf has one residue."""
    singleton = [part for part in groups if len(part) == 1]
    multi = [part for part in groups if len(part) > 1]
    total = Q(0)
    z = branches[0].rho
    for branch in branches:
        z *= branch.empty_dead
    for types in product((False, True), repeat=len(singleton)):
        root_groups = multi + [part for part, inherited in zip(singleton, types) if inherited]
        roots = {i for part in root_groups for i in part}
        falling = {len(root_groups): Q(1)}
        for i, branch in enumerate(branches):
            growth = branch.growth
            d = branch.empty_dead
            if i in roots:
                factor = branch.survival * (1 - growth) ** 2 / d
                falling = {k: value * factor for k, value in falling.items()}
            else:
                constant = (1 - growth) * growth
                slope = branch.dead_nonempty * (1 - growth) ** 2 / d
                new = Counter()
                for k, value in falling.items():
                    new[k] += value * (constant + k * slope)
                    new[k + 1] += value * slope
                falling = new
        total += sum(value * factorial(k) * z ** k / (1 - z) ** (k + 1)
                     for k, value in falling.items())
    return total * (1 - branches[0].rho)


def finite_star(branches, cutoff):
    """Independent enumeration assigning each leaf zero or one surviving ancestor."""
    total = Counter()
    rho = branches[0].rho
    for n in range(cutoff + 1):
        single_states = []
        for branch in branches:
            c = branch.growth
            d = branch.empty_dead
            extra = (1 - c) * c * d ** n
            alive = Q(0)
            if n:
                extra += n * branch.dead_nonempty * (1 - c) ** 2 * d ** (n - 1)
                alive = branch.survival * (1 - c) ** 2 * d ** (n - 1)
            single_states.append([(-1, extra), *((i, alive) for i in range(n))])
        for state in product(*single_states):
            key = []
            holders = {}
            value = (1 - rho) * rho ** n
            for leaf, (ancestor, prob) in enumerate(state):
                value *= prob
                if ancestor == -1:
                    key.append((leaf,))
                else:
                    holders.setdefault(ancestor, []).append(leaf)
            key.extend(tuple(v) for v in holders.values())
            total[tuple(sorted(key))] += value
    return total


def direct_emission(groups, observed, clocks):
    """Binary stationary symmetric substitution on independent star columns."""
    result = Q(1)
    for part in groups:
        mass = Q(0)
        for root in (0, 1):
            term = Q(1, 2)
            for i in part:
                term *= (1 + clocks[i]) / 2 if observed[i][0] == root else (1 - clocks[i]) / 2
            mass += term
        result *= mass
    return result


def verify():
    totals = Counter()
    for clock in (Q(1), Q(3, 4), Q(1, 2), Q(1, 4)):
        branch = IndelBranch.rational_half_birth(clock)
        for n, m in product(range(6), repeat=2):
            for pairs, probability in direct_pair(n, m, branch).items():
                assert pair_mass(n, m, pairs, branch) == probability
                inverse = tuple((j, i) for i, j in pairs)
                assert pair_mass(m, n, inverse, branch) == probability
                totals["pair block checks with direction reversal"] += 1

    for clocks in ((Q(1, 3), Q(1, 3), Q(1, 3)),
                   (Q(7, 8), Q(3, 4), Q(2, 3)),
                   (Q(1, 3), Q(3, 4), Q(9, 10), Q(1, 2)),
                   (Q(4, 5), Q(4, 5), Q(4, 5), Q(4, 5))):
        n = len(clocks)
        sizes = (1,) * n
        branches = tuple(IndelBranch.rational_half_birth(r) for r in clocks)
        pair_branches = {(a, b): IndelBranch.rational_half_birth(clocks[a] * clocks[b])
                         for a, b in combinations(range(n), 2)}
        pair_keys = list(pair_branches)
        finite = finite_star(branches, 9)
        states = [tuple(sorted(p)) for p in partitions(list(range(n)))]
        prior = {p: closed_star(p, branches) for p in states}
        structure = {p: tuple(tuple((row, 0) for row in part) for part in p) for p in states}
        caps = {p: tuple(pattern_caps(structure[p], sizes, pair_branches)) for p in states}
        for p in states:
            assert 0 <= prior[p] - finite[p] <= Q(1, 1024)
            for index, pair in enumerate(pair_keys):
                assert prior[p] <= caps[p][index]
                mapped = project_two(structure[p], *pair)
                restricted = sum(prior[q] for q in states if project_two(structure[q], *pair) == mapped)
                assert restricted <= caps[p][index]
                totals["star pattern upper bounds"] += 1
            totals["star prior with independent truncation check"] += 1

        def two(a, b, x, y):
            eta = clocks[a] * clocks[b]
            return (1 + eta if x == y else 1 - eta) / 4

        for letters in product((0, 1), repeat=n):
            observed = tuple((a,) for a in letters)
            exact = {p: prior[p] * direct_emission(p, observed, clocks) for p in states}
            ecap = {p: emission_cap(structure[p], observed, (Q(1, 2), Q(1, 2)), two)
                    for p in states}
            for p in states:
                assert exact[p] <= prior[p] * ecap[p]
                totals["star emission caps"] += 1
            for p, q in combinations(states, 2):
                for forward, reverse in ((Q(1, 5), Q(1, 7)), (Q(1, 7), Q(1, 5))):
                    ratio = exact[q] * reverse / (exact[p] * forward)
                    back = exact[p] * forward / (exact[q] * reverse)
                    assert exact[p] * forward * min(1, ratio) == exact[q] * reverse * min(1, back)
                    totals["detailed balance pairs"] += 1
                    for seed in range(8):
                        reference = LazyUniform(Random(seed))
                        screened = LazyUniform(Random(seed))
                        accept, evaluated = screened_decision(exact[p], forward, reverse,
                                                              lambda: exact[q], iter(caps[q]),
                                                              screened.below, ecap[q])
                        assert accept == reference.below(min(1, ratio))
                        totals["coupled acceptance comparisons"] += 1
                        totals["candidate likelihoods skipped"] += evaluated is None
    clocks = (Q(99, 100),) * 3
    branches = tuple(IndelBranch.rational_half_birth(r) for r in clocks)
    pair_branches = {(a, b): IndelBranch.rational_half_birth(clocks[a] * clocks[b])
                     for a, b in combinations(range(3), 2)}
    observed = ((0,),) * 3
    states = [tuple(tuple((row, 0) for row in part) for part in sorted(p))
              for p in partitions(list(range(3)))]

    def structure_mass(structure):
        groups = tuple(tuple(row for row, _ in col) for col in structure)
        return closed_star(groups, branches) * direct_emission(groups, observed, clocks)

    def bounder(structure):
        return pattern_caps(structure, (1, 1, 1), pair_branches)

    def two(a, b, x, y):
        eta = clocks[a] * clocks[b]
        return (1 + eta if x == y else 1 - eta) / 4

    def symbol_bounder(structure):
        return emission_cap(structure, observed, (Q(1, 2), Q(1, 2)), two)

    h = (((0, 0), (1, 0), (2, 0)),)
    alternative = (((0, 0),), ((1, 0), (2, 0)))
    qratio = Q(len(unit_neighbors(h)), len(unit_neighbors(alternative)))
    cap = min(bounder(alternative)) * symbol_bounder(alternative) * qratio / structure_mass(h)
    assert cap < Q(1, 1000)
    print("Rejection without full likelihood in the close-tip example", float(1 - cap))
    for state in states:
        for child in unit_neighbors(state):
            assert state in unit_neighbors(child)
            totals["reversible unit edges"] += 1
    for seed in range(50):
        rng = Random(seed)
        state = rng.choice(states)
        result, mass, _ = unit_step(state, structure_mass(state), structure_mass,
                                   bounder, rng, symbol_bounder)
        assert mass == structure_mass(result)
        totals["cached-state sampled updates"] += 1
    print(dict(totals))


def check_exact_integer_inputs():
    seen = []

    def below(threshold):
        seen.append(threshold)
        return Q(1, 3) < threshold

    answer = screened_decision(1, 3, 1, lambda: Q(1, 2), (Q(1, 2),), below)
    assert answer == (False, None)
    assert seen == [Q(1, 3)] and isinstance(seen[0], Q)
    assert IndelBranch.rational_half_birth(1).empty_dead == Q(0)
    assert not feasible((((0, 0),), ((0, 0),)))


if __name__ == "__main__":
    check_exact_integer_inputs()
    verify()
