#!/usr/bin/env python3
"""Independent exact checks; this script does not compile or verify Lean."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import joint_rooting as jr


def edge_roots(inside, outside):
    out = [(inside, outside)]
    if not isinstance(inside, int):
        a, b = inside
        out += edge_roots(a, (b, outside)) + edge_roots(b, (a, outside))
    return out


def all_roots(t):
    return edge_roots(t[0], t[1]) + edge_roots(t[1], t[0])


def literal_score(s, t):
    return sum(jr.triplet(s, q) == jr.triplet(t, q)
               for q in combinations(sorted(jr.leaves(s)), 3))


@lru_cache(None)
def finite_branch(fs, survival):
    """Independent pure-death ODE solution, with coefficients of exp(-lambda t).

    Every labelled pair has merger rate one. No branch-state formulas from the
    reference implementation are used here.
    """
    initial = len(fs)
    if initial <= 1:
        return ((fs, Q(1)),)
    layer = {fs: {initial * (initial-1) // 2: Q(1)}}
    result = {}
    for k in range(initial, 0, -1):
        for state, coefficients in layer.items():
            mass = sum(c * survival**rate for rate, c in coefficients.items())
            if mass:
                result[state] = mass
        next_layer = {}
        next_rate = (k-1) * (k-2) // 2
        for state, coefficients in layer.items():
            for i, j in combinations(range(k), 2):
                after = jr.forest_key([v for h, v in enumerate(state) if h not in (i, j)] +
                                      [jr.canonical((state[i], state[j]))])
                target = next_layer.setdefault(after, defaultdict(Q))
                for rate, coefficient in coefficients.items():
                    value = coefficient / (next_rate - rate)
                    target[rate] += value
                    target[next_rate] -= value
        layer = next_layer
    assert sum(result.values()) == 1 and min(result.values()) >= 0
    return tuple(result.items())


def independent_species_law(tree, branch_survivals):
    def subtree(t):
        if isinstance(t, int):
            return {(t,): Q(1)}
        out = defaultdict(Q)
        for a, pa in subtree(t[0]).items():
            for b, pb in subtree(t[1]).items():
                for fs, mass in finite_branch(jr.forest_key(a+b), branch_survivals[jr.leaves(t)]):
                    out[fs] += pa * pb * mass
        return out

    out = defaultdict(Q)
    for a, pa in subtree(tree[0]).items():
        for b, pb in subtree(tree[1]).items():
            for gene, mass in jr.root_law(jr.forest_key(a+b)):
                out[gene] += pa * pb * mass
    return {t: p for t, p in out.items() if p}


def check_consensus(counts):
    def splits(t):
        if isinstance(t, int):
            return set()
        x, y = t
        return {frozenset((jr.leaves(x), jr.leaves(y)))} | splits(x) | splits(y)

    def mismatches(x, y):
        return sum(a != b for a, b in zip(x, y))

    for n in (3, 4, 5):
        triples, profiles, groups = jr.rooted_profiles(n)
        trees = list(profiles)
        rules = {t: splits(t) for t in trees}
        all_rules = set().union(*rules.values())
        representative = {}
        for t, vec in profiles.items():
            key = jr.unrooted_splits(t)
            representative[key] = t
            row = [profiles[jr.canonical(r)] for r in jr._edge_rootings(t)]
            assert len(row) == 2*n-3 and set(row) == set(groups[key])
            assert all(mismatches(a, b) >= n-2 for a, b in combinations(row, 2))
        genes = list(representative.values())
        instances = [(x, y) for x, y in combinations(genes, 2)]
        instances += [(genes[0],), (genes[0], genes[0], genes[-1]), tuple(genes[:3])]
        for i, inputs in enumerate(instances):
            keys = [jr.unrooted_splits(t) for t in inputs]
            errors = {t: sum(min(mismatches(profiles[t], v) for v in groups[key])
                             for key in keys) for t in trees}
            for allowed in (all_rules, rules[trees[i % len(trees)]] | rules[trees[-1]]):
                opt = min(value for t, value in errors.items() if rules[t] <= allowed)
                for k in {max(opt-1, 0), opt, (n-2)**2, None}:
                    result = jr.constrained_consensus(inputs, allowed, k)
                    if k is not None and opt > k:
                        assert result is None
                    else:
                        value, tree, rooted = result
                        tree = jr.canonical(tree)
                        assert rules[tree] <= allowed and opt == errors[tree] == value
                        assert [jr.unrooted_splits(t) for t in rooted] == keys
                        assert sum(mismatches(profiles[tree], profiles[jr.canonical(t)])
                                   for t in rooted) == value
                    counts["constrained_queries"] += 1
        assert jr.constrained_consensus(genes, [], 0) is None
        assert jr.constrained_consensus(genes, []) is None


def main():
    counts = defaultdict(int)
    check_consensus(counts)

    # Root-walking agrees with an independent enumeration of all labelled trees.
    for n in (4, 5):
        triples, profiles, groups = jr.rooted_profiles(n)
        for t in jr.rooted_trees(tuple(range(n))):
            got = {tuple(jr.triplet(g, q) for q in triples) for g in all_roots(t)}
            want = set(groups[jr.unrooted_splits(t)])
            assert got == want and len(got) == 2*n-3
            counts["literal_rooting_sets"] += 1

    for q, r, g in product(range(3), range(5), range(3)):
        value = jr.optimized_score(jr.canonical(jr.quartet(q, r)), jr.canonical(jr.quartet(g, 0)))
        assert value == (4 if q == g else 1 if r == 0 else 3)
        counts["quartet_score_cells"] += 1

    for a in range(1, 101):
        for g in range(3):
            assert jr.weighted_best(a, 0, g) == (3*a+1 if g == 0 else a)
            assert jr.weighted_best(a, 1, g) == (3*a+1 if g == 0 else 3*a)
            counts["weighted_quartet_cells"] += 2

    for m in range(7):
        for sample in product(range(3), repeat=m):
            scores = {(q, r): sum(jr.optimized_score(jr.canonical(jr.quartet(q, r)),
                                                    jr.canonical(jr.quartet(g, 0))) for g in sample)
                      for q in range(3) for r in range(5)}
            best = max(scores.values())
            for q in range(3):
                nq = sample.count(q)
                assert scores[q, 0] == m + 3*nq
                assert scores[q, 1] == 3*m + nq
                assert (scores[q, 0] == best) == all(g == q for g in sample)
            counts["finite_sample_profiles"] += 1

    laws = ((Q(1, 3),)*3, (Q(1, 2), Q(1, 3), Q(1, 6)),
            (Q(5, 6), Q(1, 12), Q(1, 12)))
    for p in laws:
        for m in range(7):
            total = Q(0)
            good = [Q(0)]*3
            for sample in product(range(3), repeat=m):
                mass = Q(1)
                for g in sample:
                    mass *= p[g]
                total += mass
                for q in range(3):
                    if all(g == q for g in sample):
                        good[q] += mass
            assert total == 1
            assert good == [pq**m for pq in p]
            counts["finite_product_laws"] += 1

    for i, fs in enumerate(jr.LEFT_FORESTS):
        for j, gs in enumerate(jr.RIGHT_FORESTS):
            law = dict(jr.root_law(jr.forest_key(fs+gs)))
            assert sum(law.values()) == 1 and min(law.values()) > 0
            assert all(jr.leaves(t) == frozenset(range(5)) for t in law)
            gap = jr.expected_score(jr.FIVE_COMPETITOR, law) - jr.expected_score(jr.FIVE_TRUTH, law)
            assert gap == jr.ROOT_GAP_TABLE[i][j]
            counts["root_forest_laws"] += 1

    for u, x, y in product((Q(1, 60), Q(1, 3), Q(1)),
                           (Q(1, 2), Q(3, 4), Q(1)),
                           (Q(1, 2), Q(3, 4), Q(1))):
        direct = independent_species_law(jr.FIVE_TRUTH,
            {frozenset((0, 1)): u, frozenset((0, 1, 2)): x, frozenset((3, 4)): y})
        model = {t: p for t, p in jr.five_law(u, x, y).items() if p}
        assert direct == model
        gap = jr.expected_score(jr.FIVE_COMPETITOR, direct) - jr.expected_score(jr.FIVE_TRUTH, direct)
        assert gap == jr.gap_polynomial(u, x, y)
        counts["independent_full_gene_laws"] += 1

    for u, x, y in product((Q(0), Q(1, 60), Q(1, 3), Q(1, 2), Q(1)),
                           (Q(1, 2), Q(5, 8), Q(3, 4), Q(7, 8), Q(1)),
                           (Q(1, 2), Q(5, 8), Q(3, 4), Q(7, 8), Q(1))):
        gap = jr.gap_polynomial(u, x, y)
        assert gap >= Q(49, 240)
        counts["uniform_box_cases"] += 1

    witness = jr.five_law(Q(1, 60), Q(1, 2), Q(1, 2))
    assert jr.expected_score(jr.FIVE_TRUTH, witness) == Q(14639, 1600)
    assert jr.expected_score(jr.FIVE_COMPETITOR, witness) == Q(1177, 120)
    assert jr.gap_polynomial(Q(1, 60), Q(1, 2), Q(1, 2)) == Q(3163, 4800)
    assert jr.gap_polynomial(Q(1), Q(1, 2), Q(1, 2)) == Q(49, 240)
    unrooted = defaultdict(Q)
    for gene, mass in witness.items():
        unrooted[jr.unrooted_splits(gene)] += mass
    assert len(unrooted) == 15 and min(unrooted.values()) == Q(1, 14400)

    report = {"status": "passed", "arithmetic": "exact rational",
              "checks": dict(sorted(counts.items())),
              "five_taxon_gap": "3163/4800", "uniform_gap": "49/240"}
    (ROOT / "checks" / "results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
