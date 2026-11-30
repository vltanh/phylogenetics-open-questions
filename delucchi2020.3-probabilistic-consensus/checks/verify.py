#!/usr/bin/env python3
"""Exact sanity checks; they do not substitute for the unrestricted proof."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from collections import Counter
from pathlib import Path
import json


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for i in range(total + 1):
        for tail in compositions(total - i, parts - 1):
            yield (i,) + tail


def associative(k, n):
    for x, y, z, w in product(range(n), repeat=4):
        lhs = sum(k[x][y][u] * k[u][z][w] for u in range(n))
        rhs = sum(k[y][z][u] * k[x][u][w] for u in range(n))
        if lhs != rhs:
            return False
    return True


def grid_check(n, denominator):
    rows = list(compositions(denominator, n))
    pairs = list(combinations(range(n), 2))
    seen = accepted = 0
    for choice in product(rows, repeat=len(pairs)):
        k = [[None for _ in range(n)] for _ in range(n)]
        for x in range(n):
            k[x][x] = tuple(denominator if z == x else 0 for z in range(n))
        for (x, y), row in zip(pairs, choice):
            k[x][y] = k[y][x] = row
        seen += 1
        if not associative(k, n):
            continue
        accepted += 1
        assert all(sum(v > 0 for v in row) == 1 for plane in k for row in plane)
        op = [[row.index(denominator) for row in plane] for plane in k]
        assert all(op[op[x][y]][z] == op[x][op[y][z]]
                   for x, y, z in product(range(n), repeat=3))
        # Independent direct representation check: left columns are table rows.
        left = [[[k[x][j][i] for j in range(n)] for i in range(n)] for x in range(n)]
        assert len({tuple(map(tuple, a)) for a in left}) == n
        for x, y, i, j in product(range(n), repeat=4):
            lhs = sum(left[x][i][u] * left[y][u][j] for u in range(n))
            rhs = sum(k[x][y][z] * left[z][i][j] for z in range(n))
            assert lhs == rhs
    return {"states": n, "denominator": denominator, "tables": seen,
            "associative": accepted, "nondeterministic_associative": 0}


def empirical(profile, weights, n):
    return tuple(sum((w for t, w in zip(profile, weights) if t == s), Q(0))
                 for s in range(n))


def push(p, mapping, n):
    return tuple(sum((p[s] for s in range(len(p)) if mapping[s] == t), Q(0))
                 for t in range(n))


def empirical_check():
    comparisons = 0
    feature_checks = 0
    for size in range(1, 5):
        for profile in product(range(3), repeat=size):
            weight_families = [tuple(Q(1, size) for _ in range(size)),
                               tuple(Q(i + 1, size * (size + 1) // 2)
                                     for i in range(size))]
            for weights in weight_families:
                law = empirical(profile, weights, 3)
                assert sum(law) == 1 and all(v >= 0 for v in law)
                for mapping in product(range(2), repeat=3):
                    lhs = push(law, mapping, 2)
                    rhs = empirical(tuple(mapping[t] for t in profile), weights, 2)
                    assert lhs == rhs
                    comparisons += 1
                for feature_mask in range(8):
                    if all(feature_mask & (1 << t) for t in profile):
                        assert all(not mass or feature_mask & (1 << t)
                                   for t, mass in enumerate(law))
                        feature_checks += 1
    return {"pushforward_comparisons": comparisons,
            "unanimous_feature_checks": feature_checks}


def mix(a, p, b, q):
    return tuple((a * pi + b * qi) / (a + b) for pi, qi in zip(p, q))


def pooling_check():
    laws = [(Q(1), Q(0), Q(0)), (Q(0), Q(1), Q(0)),
            (Q(0), Q(0), Q(1)), (Q(1, 2), Q(1, 2), Q(0)),
            (Q(1, 3), Q(1, 3), Q(1, 3))]
    comparisons = 0
    for a, b, c in product(range(1, 4), repeat=3):
        for p, q, r in product(laws, repeat=3):
            lhs = mix(a + b, mix(a, p, b, q), c, r)
            rhs = mix(a, p, b + c, mix(b, q, c, r))
            assert lhs == rhs
            comparisons += 1
    p, q = laws[0], laws[1]
    lhs = mix(1, mix(1, p, 1, p), 1, q)
    rhs = mix(1, p, 1, mix(1, p, 1, q))
    assert lhs == (Q(1, 2), Q(1, 2), Q(0))
    assert rhs == (Q(3, 4), Q(1, 4), Q(0))
    return {"positive_mass_associativity_comparisons": comparisons,
            "equal_weight_nonassociativity_total_variation": "1/4"}



def priority_check():
    """Check all seeds, subsets and symmetries on four abstract states."""
    states = tuple(range(4))
    seeds = list(permutations(states))
    profiles = [frozenset(i for i in states if mask & (1 << i)) for mask in range(1, 16)]
    choose = lambda seed, profile: min(profile, key=lambda i: seed[i])
    laws = {}
    for profile in profiles:
        counts = Counter(choose(seed, profile) for seed in seeds)
        law = tuple(Q(counts[i], len(seeds)) for i in states)
        assert all(law[i] == (Q(1, len(profile)) if i in profile else 0) for i in states)
        laws[profile] = law
    grouping = assoc = neutral = 0
    for seed in seeds:
        op = lambda x, y: choose(seed, {x, y})
        for x, y, z in product(states, repeat=3):
            assert op(op(x, y), z) == op(x, op(y, z))
            assert op(x, y) == op(y, x) and op(x, x) == x
            assert op(x, y) in (x, y)
            assoc += 1
        for p, q in product(profiles, repeat=2):
            assert choose(seed, p | q) == op(choose(seed, p), choose(seed, q))
            grouping += 1
    for relabel in seeds:
        for profile in profiles:
            mapped = frozenset(relabel[i] for i in profile)
            assert laws[mapped] == push(laws[profile], relabel, 4)
            neutral += 1
    return {"states": 4, "persistent_seeds": len(seeds),
            "nonempty_profiles": len(profiles), "associativity_checks": assoc,
            "grouping_checks": grouping, "neutrality_checks": neutral,
            "uniform_distinct_input_laws": len(laws)}


def four_taxon_check():
    """Literal hierarchy certificates for the analytic 5/6 and 1/12 proof."""
    n, full = 4, 15
    mandatory = {0, full, *(1 << i for i in range(n))}
    optional = [c for c in range(1, full) if c.bit_count() >= 2]
    laminar = lambda h: all(not (c & d) or c & d in (c, d) for c in h for d in h)
    trees = []
    for bits in product((False, True), repeat=len(optional)):
        h = frozenset(mandatory | {c for c, keep in zip(optional, bits) if keep})
        if laminar(h):
            trees.append(h)
    assert len(trees) == 26
    splits = lambda h: all(any(a and b and not (a & b) and (a | b) == c
                                for a in h for b in h)
                           for c in h if c.bit_count() > 1)
    binary = [h for h in trees if splits(h)]
    assert len(binary) == 15
    assert all((h in binary) == (len(h) == 2 * n) for h in trees)
    display = lambda h, a, b, c: any(
        cluster & (1 << a) and cluster & (1 << b) and not cluster & (1 << c)
        for cluster in h)
    restrict = lambda h, support: frozenset(c & support for c in h)
    rename = lambda h, perm: frozenset(
        sum(1 << perm[i] for i in range(n) if cluster & (1 << i)) for cluster in h)
    first = frozenset((0, 1, 2, 4, 8, 3, 7, 15))
    second = frozenset((0, 1, 2, 4, 8, 5, 7, 15))
    third = frozenset((0, 1, 2, 4, 8, 6, 14, 15))
    profile = (first, second, third)
    assert all(h in binary and display(h, 1, 2, 3) for h in profile)
    abc = tuple(restrict(h, 7) for h in profile)
    abd = tuple(restrict(h, 11) for h in profile)
    assert display(abc[0], 0, 1, 2) and display(abc[1], 0, 2, 1)
    assert display(abc[2], 1, 2, 0)
    assert abd[0] == abd[1] and display(abd[0], 0, 1, 3) and display(abd[2], 1, 3, 0)
    pair = (abd[0], abd[2])
    assert Counter(rename(h, (1, 0, 2, 3)) for h in abc) == Counter(abc)
    assert Counter(rename(h, (2, 1, 0, 3)) for h in abc) == Counter(abc)
    assert Counter(rename(h, (3, 1, 2, 0)) for h in pair) == Counter(pair)
    restriction_checks = 0
    for h in trees:
        assert not display(h, 1, 2, 3) or display(h, 1, 2, 0) or display(h, 0, 1, 3)
        for a, b, c in permutations(range(n), 3):
            assert sum((display(h, a, b, c), display(h, a, c, b), display(h, b, c, a))) <= 1
            for support in (7, 11):
                if all(support & (1 << i) for i in (a, b, c)):
                    assert display(restrict(h, support), a, b, c) == display(h, a, b, c)
                    restriction_checks += 1
    assert Q(1, 3) + Q(1, 2) == Q(5, 6)
    assert (1 - Q(5, 6)) / 2 == Q(1, 12)
    # The classical persistent-priority law is uniform over distinct inputs.
    # Its full profile has three states, whose ABD restrictions have multiplicities 2:1.
    priority_push = Counter(abd)
    projected = {h: Q(count, 3) for h, count in priority_push.items()}
    restricted = {h: Q(1, 2) for h in pair}
    tv = sum(abs(projected[h] - restricted[h]) for h in pair) / 2
    assert tv == Q(1, 6)
    return {"rooted_four_taxon_hierarchies": len(trees), "binary_hierarchies": len(binary),
            "witness_inputs": [sorted(h) for h in profile],
            "profile_symmetries": 3, "cover_checks": len(trees),
            "restriction_triple_checks": restriction_checks,
            "analytic_upper_bound": "5/6", "worst_restriction_error_lower_bound": "1/12",
            "priority_witness_restriction_tv": str(tv),
            "linear_programming_needed_for_proof": False}


def main():
    grids = [grid_check(2, d) for d in (1, 2, 3, 4)]
    grids += [grid_check(3, d) for d in (1, 2, 3, 4)]
    grids += [grid_check(4, 1)]
    assert all(r["associative"] == {2: 2, 3: 9, 4: 76}[r["states"]] for r in grids)
    report = {"arithmetic": "exact integers and fractions", "kernel_grids": grids,
              "empirical": empirical_check(), "pooling": pooling_check(),
              "persistent_priority": priority_check(), "four_taxon": four_taxon_check(),
              "lean_compiled": False,
              "scope": "finite checks support, but do not prove, the unrestricted theorem"}
    out = Path(__file__).with_name("verification.json")
    out.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
