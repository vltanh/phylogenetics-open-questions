#!/usr/bin/env python3
"""Independent exhaustive oracles and exact rational checks; no Lean compilation."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product, combinations
from math import factorial
from pathlib import Path
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from duplicate_trees import (Canonicalizer, TreeView, State, ExponentialProposal,
    orbit_size, nni_multiplicities, replace_at, clade_support,
    cfn_site_probability, markov_site_probability, mh_step, demo)


def norm(tree):
    if isinstance(tree, int):
        return tree, (0, tree)
    a, ka = norm(tree[0])
    b, kb = norm(tree[1])
    if ka > kb:
        a, b, ka, kb = b, a, kb, ka
    return (a, b), (1, ka, kb)


@lru_cache(None)
def trees(n):
    if n == 1:
        return (0,)
    outputs = {}
    for old in trees(n - 1):
        view = TreeView(old)
        for i, node in enumerate(view.nodes):
            new, key = norm(replace_at(old, view.path(i), (node, n - 1)))
            assert key not in outputs, "Prune-new-leaf inverse must be unique"
            outputs[key] = new
    return tuple(outputs.values())


def map_leaves(tree, f):
    view, result = TreeView(tree), {}
    for i in reversed(range(len(view.nodes))):
        child = view.children[i]
        result[i] = f(view.colour[i]) if child is None else (result[child[0]], result[child[1]])
    return result[0]


def labelings(tree, groups):
    view = TreeView(tree)
    colours = sorted(groups)
    for choices in product(*(list(permutations(groups[c])) for c in colours)):
        pools = {c: iter(v) for c, v in zip(colours, choices)}
        result = {}
        for i in reversed(range(len(view.nodes))):
            child = view.children[i]
            result[i] = (next(pools[view.colour[i]]) if child is None
                         else (result[child[0]], result[child[1]]))
        yield result[0]


def clades(tree):
    if isinstance(tree, int):
        return frozenset([tree]), {frozenset([tree])}
    a, ca = clades(tree[0])
    b, cb = clades(tree[1])
    return a | b, ca | cb | {a | b}


def decorated_code(tree, fidelity):
    view, codes = TreeView(tree), {}
    for i in reversed(range(len(view.nodes))):
        child = view.children[i]
        if child is None:
            codes[i] = (0, view.colour[i])
        else:
            a, b = child
            pair = sorted([(codes[a], fidelity[a - 1]), (codes[b], fidelity[b - 1])])
            codes[i] = (1, pair[0], pair[1])
    return codes[0]


def orbit_and_nni_checks():
    checked_trees = checked_classes = checked_edges = support_queries = 0
    for colours in ([0, 0, 1], [0, 0, 1, 1], [0, 0, 0, 1, 1],
                    [0, 0, 0, 1, 1, 2], [0] * 6 + [1]):
        n, canon = len(colours), Canonicalizer()
        groups = defaultdict(list)
        for i, colour in enumerate(colours):
            groups[colour].append(i)
        counts, reps = Counter(), {}
        for tree in trees(n):
            out, key = canon.topology(map_leaves(tree, lambda i: colours[i]))
            counts[key] += 1
            reps[key] = out
        moves = {k: nni_multiplicities(t, canon) for k, t in reps.items()}
        for key, tree in reps.items():
            assert orbit_size(tree, canon) == counts[key]
            assert sum(v[1] for v in moves[key].values()) == 2 * (n - 2)
            for dest, (_, count) in moves[key].items():
                assert counts[key] * count == counts[dest] * moves[dest][key][1]
                checked_edges += 1
            if n <= 6:
                labelled = list(labelings(tree, groups))
                actual_clades = [clades(t)[1] for t in labelled]
                for size in range(1, n + 1):
                    for subset in combinations(range(n), size):
                        A = frozenset(subset)
                        expected = Q(sum(A in cs for cs in actual_clades), len(labelled))
                        profile = Counter(colours[i] for i in A)
                        assert clade_support(tree, profile) == expected
                        support_queries += 1
        checked_trees += len(trees(n))
        checked_classes += len(reps)
    return dict(labelled_trees=checked_trees, coloured_classes=checked_classes,
                directed_colour_edges=checked_edges, labelled_clade_queries=support_queries)


def chart_lift_check():
    colours, canon = [0, 0, 1, 1], Canonicalizer()
    groups = {0: [0, 1], 1: [2, 3]}
    reps = {}
    original, lifted = {}, defaultdict(Q)
    for tree in trees(4):
        out, key = canon.topology(map_leaves(tree, lambda i: colours[i]))
        reps[key] = out
        for fidelity in product((Q(1, 3), Q(2, 3)), repeat=6):
            p = cfn_site_probability(tree, {0: 0, 1: 0, 2: 1, 3: 1}, fidelity)
            original[decorated_code(tree, fidelity)] = p
    contributions = 0
    for tree in reps.values():
        m = orbit_size(tree, canon)
        for fidelity in product((Q(1, 3), Q(2, 3)), repeat=6):
            p = cfn_site_probability(tree, {0: 0, 1: 1}, fidelity)
            for labelled in labelings(tree, groups):
                lifted[decorated_code(labelled, fidelity)] += m * p / 4
                contributions += 1
    assert dict(lifted) == original
    # Both topological multiplicities and automorphism-fixed length assignments occur.
    assert len({orbit_size(t, canon) for t in reps.values()}) > 1
    return dict(full_labelled_metric_states=len(original), chart_lift_contributions=contributions)


def obstruction_checks():
    cases, topology_count = [], 0
    for m in range(2, 7):
        n, E = m + 2, 2 * m + 1
        rho = Q(1, 8 * E)
        total = good = Q(0)
        ngood = 0
        duplicate_labels = frozenset(range(m))
        for tree in trees(m + 1):
            # The removed outgroup B=10 is attached at the root. C=01 is label m.
            ps = []
            for bit in (0, 1):
                states = {i: 0 for i in range(m)}
                states[m] = bit
                p = cfn_site_probability(tree, states, (rho,) * E, anchor_state=1 - bit)
                assert Q(7, 8) / (2 ** n) <= p <= Q(8, 7) / (2 ** n)
                ps.append(p)
            weight = ps[0] * ps[1]
            total += weight
            if duplicate_labels in clades(tree)[1]:
                good += weight
                ngood += 1
        assert len(trees(m + 1)) == (2 * m - 1) * ngood
        bound = Q(4096, 4096 + 2401 * (2 * m - 2))
        assert good / total <= bound < Q(1, m)
        cases.append(dict(m=m, topologies=len(trees(m + 1)), monophyletic=ngood,
                          posterior_monophyly=float(good / total), upper_bound=float(bound)))
        topology_count += len(trees(m + 1))
    # The scalar part is exact over a much larger arbitrary-m range.
    for m in range(2, 10002):
        assert Q(4096, 4096 + 2401 * (2 * m - 2)) < Q(1, m)
    return dict(exhaustive_topologies=topology_count, cases=cases, scalar_sizes=10000)


def large_input_check():
    canon, tree = Canonicalizer(), (0, 1)
    for _ in range(9998):
        tree = (tree, 0)
    tree, _ = canon.topology(tree)
    view = TreeView(tree)
    assert view.edges == 19998
    rng, proposal = random.Random(7), ExponentialProposal()
    state = State(tree, proposal.draw(view.edges, rng))
    state, accepted = mh_step(state, lambda _, x: proposal.logpdf(x),
                              proposal, rng, canon, lazy_probability=0)
    assert accepted and TreeView(state.tree).edges == 19998
    assert 0 <= clade_support(state.tree, {0: 2}) <= 1
    return dict(leaves=10000, branch_coordinates=19998, accepted_exact_prior_step=accepted)


def exponential_prior_check():
    """Exact integration of SHARED branch lengths as a four-state edge matrix."""
    checked, cases = 0, []
    for m in range(2, 5):
        n, E = m + 2, 2 * m + 1
        u, v = Q(1, 24 * E + 1), Q(1, 48 * E + 1)
        matrix = []
        for a in range(4):
            row = []
            for b in range(4):
                s = 1 if (a // 2) == (b // 2) else -1
                t = 1 if (a % 2) == (b % 2) else -1
                row.append((1 + (s + t) * u + s * t * v) / 4)
            assert sum(row) == 1 and min(row) > 0
            matrix.append(row)
        assert v > u * u  # replacing v by u^2 would incorrectly unshare the lengths
        assert E * (2 * u + v) <= Q(1, 8)
        total = good = Q(0)
        for tree in trees(m + 1):
            states = {i: 0 for i in range(m)}
            states[m] = 1
            p = markov_site_probability(tree, states, [matrix] * E, [Q(1, 4)] * 4, 2)
            assert Q(7, 8) <= p * 4 ** n <= Q(8, 7)
            total += p
            if frozenset(range(m)) in clades(tree)[1]:
                good += p
            checked += 1
        bound = Q(64, 64 + 49 * (2 * m - 2))
        assert good / total <= bound < Q(1, m)
        cases.append(dict(m=m, posterior_monophyly=float(good / total), upper_bound=float(bound)))
    return dict(exact_shared_length_integrations=checked, cases=cases)


def main():
    result = {"orbits_nni_clades": orbit_and_nni_checks(), "full_chart_lift": chart_lift_check(),
              "deletion_obstruction": obstruction_checks(), "large_input": large_input_check(),
              "ordinary_exponential_prior": exponential_prior_check(),
              "continuous_sampler_smoke": demo(steps=300),
              "verification_boundary": "Exact Python checks and source review; Lean not compiled"}
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
