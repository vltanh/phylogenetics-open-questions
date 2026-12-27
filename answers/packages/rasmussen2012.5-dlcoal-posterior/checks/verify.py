#!/usr/bin/env python3
"""Exact-rational checks of coefficient and coalescent kernels and a bridge example."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from math import comb, exp, isclose, log, prod
from pathlib import Path
from random import Random


def add(left, right):
    return tuple(a + b for a, b in zip(left, right))


def truncated_convolution(f, g, limit):
    weights = defaultdict(Q)
    for u, p in f.items():
        for v, q in g.items():
            w = add(u, v)
            if all(a <= b for a, b in zip(w, limit)):
                weights[w] += p * q
    return dict(weights)


def geometric_mark_probabilities(birth, eta, growth, mark, bound):
    divisor = 1 + birth * mark * eta
    survive = mark * growth / divisor
    split = 1 - 1 / divisor
    return [1 - survive] + [
        survive * (1 - split) * split ** (k - 1) for k in range(1, bound + 1)
    ]


def marked_coefficients(g, limit, birth, eta, growth):
    zero = tuple(0 for _ in limit)
    mark = 1 - g.get(zero, Q(0))
    p = geometric_mark_probabilities(birth, eta, growth, mark, sum(limit))
    result = {zero: p[0]}
    if not mark:
        return result
    h = {v: q / mark for v, q in g.items() if v != zero}
    current = {zero: Q(1)}
    for k in range(1, len(p)):
        current = truncated_convolution(current, h, limit)
        for v, weight in current.items():
            result[v] = result.get(v, Q(0)) + p[k] * weight
    return result


def raw_process_coefficients(g, limit, birth, eta, growth):
    """Independent expansion of the composed unmarked one-family rational pgf."""
    zero = tuple(0 for _ in limit)
    p0 = 1 - growth / (1 + birth * eta)
    q = 1 - 1 / (1 + birth * eta)
    # The raw pgf (p0 + ((1-p0)(1-q)-p0*q)g)/(1-qg).
    b = (1 - p0) * (1 - q) - p0 * q
    constant = 1 - q * g.get(zero, Q(0))
    result = {}
    vectors = sorted(product(*(range(c + 1) for c in limit)), key=sum)
    for v in vectors:
        rhs = b * g.get(v, Q(0)) + (p0 if v == zero else 0)
        for u, weight in g.items():
            if u != zero and all(a <= z for a, z in zip(u, v)):
                residual = tuple(a - z for a, z in zip(v, u))
                rhs += q * weight * result[residual]
        result[v] = rhs / constant
    return result


def verify_coefficients():
    limit = (4, 4)
    zero = (0, 0)
    laws = [
        (Q(1), Q(0), Q(1)),      # zero duration
        (Q(1), Q(3, 2), Q(1)),   # equal birth and death
        (Q(2), Q(1, 3), Q(4, 3)),
        (Q(1, 2), Q(1, 5), Q(4, 5)),
        (Q(0), Q(3, 5), Q(2, 5)),
    ]
    cases = [
        {zero: Q(1)},
        {(1, 0): Q(1)},
        {zero: Q(2, 3), (1, 1): Q(1, 3)},
        {zero: Q(1, 5), (1, 0): Q(1, 5), (0, 1): Q(1, 5), (2, 1): Q(1, 5)},
    ]
    # Also compose two edge distributions with an additional stem branch.
    for left, right in product(laws, repeat=2):
        e1 = raw_process_coefficients({(1, 0): Q(1)}, limit, *left)
        e2 = raw_process_coefficients({(0, 1): Q(1)}, limit, *right)
        cases.append(truncated_convolution(e1, e2, limit))
    checked = 0
    for law, downstream in product(laws, cases):
        result = marked_coefficients(downstream, limit, *law)
        independent = raw_process_coefficients(downstream, limit, *law)
        for v in independent:
            assert result.get(v, Q(0)) == independent[v], (law, downstream, v)
            checked += 1
    return checked


@lru_cache(None)
def count_transition(initial, final, u):
    """Partial fractions for a pure-death process with u=exp(-d/(2N))."""
    if initial == 0:
        return Q(final == 0)
    if not 1 <= final <= initial:
        return Q(0)
    rates = {k: comb(k, 2) for k in range(final, initial + 1)}
    numerator = prod(rates[k] for k in range(final + 1, initial + 1))
    return sum(
        Q(numerator, prod(other - rate for j, other in rates.items() if i != j)) * u ** rate
        for i, rate in rates.items()
    )


def mask(tree):
    if isinstance(tree, int):
        return 1 << tree
    return mask(tree[0]) | mask(tree[1])


def canonical_pair(left, right):
    return tuple(sorted((left, right), key=mask))


def target_clades(tree):
    if isinstance(tree, int):
        return {}
    left, right = tree
    return target_clades(left) | target_clades(right) | {
        tuple(sorted((mask(left), mask(right)))): mask(tree)
    }


def edge_targets(configuration, mates, weights, u):
    """Count the full legal path table for this input configuration."""
    current = {configuration: 1}
    i = len(configuration)
    divisor = 1
    while current:
        for final_config, count in current.items():
            weights[final_config] += count_transition(i, len(final_config), u) * Q(count, divisor)
        j = len(next(iter(current)))
        if j < 2:
            break
        divisor *= comb(j, 2)
        after = defaultdict(int)
        for start, count in current.items():
            for left, right in combinations(start, 2):
                merged = mates.get((left, right))
                if merged is not None:
                    end = tuple(sorted((set(start) - {left, right}) | {merged}))
                    after[end] += count
        current = after


def edge_probability(configurations, mates, u):
    result = defaultdict(Q)
    for config, weight in configurations.items():
        if not weight:
            continue
        conditional = defaultdict(Q)
        edge_targets(config, mates, conditional, u)
        for after, mass in conditional.items():
            result[after] += weight * mass
    return result


def all_edge_trajectories(initial, u):
    """Enumerate pair trajectories without target gates, including branch maps."""
    m = len(initial)
    outcome = defaultdict(Q)

    def visit(lineages, pair_chance, mergers):
        state = tuple(lineages)
        outcome[state, mergers] += pair_chance * count_transition(m, len(state), u)
        if len(state) < 2:
            return
        next_chance = pair_chance / comb(len(state), 2)
        for i, j in combinations(range(len(state)), 2):
            left, right = state[i], state[j]
            merged = canonical_pair(left, right)
            after = sorted([tree for l, tree in enumerate(state) if l not in (i, j)] + [merged], key=mask)
            visit(after, next_chance, mergers | {mask(merged)})

    visit(tuple(sorted(initial, key=mask)), Q(1), frozenset())
    return outcome


def verify_labellings():
    examples = [
        (((0, 1), (2, 3)), ((0, 1, 2, 3),), 8),
        ((((0, 1), 2), 3), ((0, 1, 2, 3),), 2),
        (((0, 1), (2, 3)), ((0, 2), (1, 3)), 2),
        (((0, 1), (2, 3)), ((0, 1), (2, 3)), 4),
    ]
    count = 0
    for tree, species_slots, automorphisms in examples:
        masses = defaultdict(int)
        slots = tuple(x for group in species_slots for x in group)
        for labels in product(*(permutations(group) for group in species_slots)):
            assignment = dict(zip(slots, [x for group in labels for x in group]))

            def relabel(node):
                if isinstance(node, int):
                    return assignment[node]
                return canonical_pair(relabel(node[0]), relabel(node[1]))

            masses[relabel(tree)] += 1
        assert set(masses.values()) == {automorphisms}
        count += sum(masses.values())
    return count


def verify_coalescent():
    cases = 0
    branch_cases = [
        (4, ((0, 1), (2, 3)), (Q(1), Q(1), Q(0))),
        (4, ((0, 1), (2, 3)), (Q(1, 2), Q(2, 3), Q(0))),
        (5, ((0, 1, 2), (3, 4)), (Q(1, 3), Q(1, 2), Q(0))),
        (5, ((0, 1, 2), (3, 4)), (Q(1, 3), Q(1, 2), Q(3, 4))),
    ]
    for n, (left, right), (u_left, u_right, u_top) in branch_cases:
        weights_full = defaultdict(Q)
        left_paths = all_edge_trajectories(left, u_left)
        right_paths = all_edge_trajectories(right, u_right)
        for (l_config, _), l_weight in left_paths.items():
            for (r_config, _), r_weight in right_paths.items():
                if not l_weight or not r_weight:
                    continue
                for (end, _), mass in all_edge_trajectories(l_config + r_config, u_top).items():
                    if len(end) == 1:
                        weights_full[end[0]] += l_weight * r_weight * mass
        topology_count = prod(range(1, 2 * n - 2, 2))
        assert len(weights_full) == topology_count
        completion = sum(weights_full.values())
        left_counts = {i: count_transition(len(left), i, u_left) for i in range(1, len(left) + 1)}
        right_counts = {j: count_transition(len(right), j, u_right) for j in range(1, len(right) + 1)}
        assert completion == sum(
            p * q * count_transition(i + j, 1, u_top)
            for i, p in left_counts.items() for j, q in right_counts.items()
        ) > 0
        for topology, exact in weights_full.items():
            mates = target_clades(topology)
            l_init = {tuple(1 << leaf for leaf in left): Q(1)}
            r_init = {tuple(1 << leaf for leaf in right): Q(1)}
            l_inter = edge_probability(l_init, mates, u_left)
            r_inter = edge_probability(r_init, mates, u_right)
            both = defaultdict(Q)
            for l_config, l_weight in l_inter.items():
                for r_config, r_weight in r_inter.items():
                    both[tuple(sorted(l_config + r_config))] += l_weight * r_weight
            computed = edge_probability(both, mates, u_top)[((1 << n) - 1,)]
            assert computed == exact
            assert computed / completion <= 1
            cases += 1

    # Daughter with three inputs completes in its own population with
    # one-third probability per compatible labeled topology given completion.
    daughter_expected = Q(1, 3)
    u = Q(1, 2)
    daughter_target = canonical_pair(canonical_pair(0, 1), 2)
    daughter = edge_probability({(1, 2, 4): Q(1)}, target_clades(daughter_target), u)[(7,)]
    assert daughter / count_transition(3, 1, u) == daughter_expected
    # In the independent mother module, token 0 enters along the population
    # already containing 1. Leaf 2 arrives at the rootward boundary.
    mother_mates = target_clades(canonical_pair(canonical_pair(0, 1), 2))
    post_attachment = edge_probability({(1, 2): Q(1)}, mother_mates, Q(3, 4))
    pre_ancestor = {tuple(sorted(config + (4,))): mass for config, mass in post_attachment.items()}
    mother = edge_probability(pre_ancestor, mother_mates, Q(0))[(7,)]
    assert mother == 1 - Q(2, 3) * Q(3, 4)
    # The branch of the first merger is the only ambiguous mapping coordinate.
    traces = defaultdict(Q)
    for (from_branch, done), p in all_edge_trajectories((0, 1), Q(3, 4)).items():
        if not p:
            continue
        for (end, _), q in all_edge_trajectories(from_branch + (2,), Q(0)).items():
            if end == (canonical_pair(canonical_pair(0, 1), 2),):
                traces[bool(done)] += p * q / mother
    assert traces == {False: Q(1, 2), True: Q(1, 2)}
    assert mother * daughter_expected == Q(1, 6)
    return cases


def verify_metropolis():
    checks = 0
    prior = [Q(1, 6), Q(1, 4), Q(1, 12), Q(1, 2)]
    possible = [Q(0), Q(1, 5), Q(3, 4), Q(1)]
    for likelihood in product(possible, repeat=len(prior)):
        Z = sum(p * w for p, w in zip(prior, likelihood))
        if not Z:
            continue
        posterior = [p * w / Z for p, w in zip(prior, likelihood)]
        positive = [i for i, w in enumerate(likelihood) if w]
        transitions = {}
        for i in positive:
            row = [p * min(Q(1), w / likelihood[i]) for p, w in zip(prior, likelihood)]
            row[i] += 1 - sum(row)
            transitions[i] = row
        for i in positive:
            row = transitions[i]
            assert all(row[j] >= Z * posterior[j] for j in range(len(prior)))
            assert all(posterior[i] * row[j] == posterior[j] * transitions[j][i] for j in positive)
            dist = [Q(i == j) for j in range(len(prior))]
            for k in range(1, 6):
                dist = [sum(dist[r] * transitions[r][j] for r in positive) for j in range(len(prior))]
                assert sum(abs(a - b) for a, b in zip(dist, posterior)) / 2 <= (1 - Z) ** k
                checks += 1
    return checks


def bridge_example():
    d = log(2)
    random = Random(374119)
    seen, above = 0, 0
    draws = 100000
    # Pure birth at rate one on each terminal edge, two copies in A,
    # 2*N_A=1. The reconstructed Yule time equals forward time.
    for _ in range(draws):
        time = log(1 + (exp(d) - 1) * random.random())
        u = exp(-time)
        outcome = random.random()
        seen += outcome < 1 - 2 * u / 3
        above += outcome < u / 3
    expected_accept = 1 - 2 * d / 3
    expected_above = d / (3 * expected_accept)
    assert isclose(seen / draws, expected_accept, abs_tol=0.007)
    assert isclose(above / seen, expected_above, abs_tol=0.009)
    return {
        "draws": draws,
        "seed": 374119,
        "accepted": seen,
        "reconciliations_merging_above_split": above,
        "formula_acceptance": expected_accept,
        "formula_probability_above_split": expected_above,
    }


def main():
    result = {
        "coefficient_comparisons": verify_coefficients(),
        "labelling_assignments": verify_labellings(),
        "topology_probability_comparisons": verify_coalescent(),
        "finite_chain_total_variation_checks": verify_metropolis(),
        "bridge_example": bridge_example(),
    }
    path = Path(__file__).with_name("results.json")
    result_text = json.dumps(result, indent=2) + "\n"
    if not path.exists():
        path.write_text(result_text)
    else:
        assert path.read_text() == result_text
    print(result_text, end="")


if __name__ == "__main__":
    main()
