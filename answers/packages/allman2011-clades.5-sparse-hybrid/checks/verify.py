"""Check the sparse estimator and finite-sample comparison on exact data."""

import json
import random
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import lcm, prod
from pathlib import Path

from coalescent import clades, leaves, marginals, rooted_trees, species_distribution
from comparisons import check_comparisons
from infer import bits, compatible, hierarchy_newick, infer, invariant_range, summarize

if not __debug__:
    raise SystemExit("Use Python with assertions enabled.")

ROOT = Path(__file__).resolve().parents[1]
R = random.Random(1542011)
counts = {
    "subset_invariant_comparisons": 0,
    "sparse_profiles": 0,
    "msc_models": 0,
    "msc_gene_outcomes": 0,
    "star_aggregations": 0,
    "moment_inequalities": 0,
}


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & mask


def direct_score(p, A, C, a, b):
    return sum(
        (
            p.get(S | a | C, Q(0)) - p.get(S | b | C, Q(0))
            for S in subsets(A & ~(a | b))
        ),
        Q(0),
    )


def dense_residual(p, A, n):
    answer = Q(0)
    for C in subsets(((1 << n) - 1) & ~A):
        if not C:
            continue
        for a, b in combinations(bits(A), 2):
            answer = max(answer, abs(direct_score(p, A, C, a, b)))
            counts["subset_invariant_comparisons"] += 1
    return answer


def dense_estimator(p, n, tau):
    K = {c for c, q in p.items() if q > 0}
    A = {c for c in K if p[c] > Q(1, 3) + tau}
    low = {
        c
        for c in K
        if c not in A
        and all(compatible(c, b) for b in A)
        and dense_residual(p, c, n) <= tau
    }
    pre = A | low
    return {a for a in pre if all(compatible(a, b) for b in pre)}


def pair_depth(tree, pair):
    """Depth of the most recent common ancestor of a pair, from the root."""
    for child in tree:
        if leaves(child) & pair == pair:
            return 1 + pair_depth(child, pair)
    return 0


def check_star(law, survival, p, residual, n):
    full = (1 << n) - 1
    assert set(p) == {x for x in range(1, full) if x.bit_count() >= 2}
    eta = 1 - max(survival.values())
    assert all(p[x] >= eta ** (n - 2) for x in survival)
    distance = {}
    for a, c in combinations(bits(full), 2):
        pair = a | c
        d = sum(w * 2 * (n - pair_depth(g, pair)) for g, w in law.items())
        assert d == 2 * (n - sum(w for D, w in p.items() if D & pair == pair))
        distance[pair] = d
    for A in p:
        witness = False
        for a, b in permutations(bits(A), 2):
            for c in bits(full ^ A):
                F = [direct_score(p, A, C, a, b) for C in subsets(full ^ A) if C & c]
                diff = distance[b | c] - distance[a | c]
                assert len(F) == 2 ** (n - A.bit_count() - 1)
                assert 2 * sum(F) == diff
                assert max(F) >= diff / (2 * len(F))
                counts["star_aggregations"] += 1
                path = [v for B, v in survival.items() if B & a and B & c and not B & b]
                if path:
                    assert diff >= 2 * (1 - prod(path)) >= 2 * eta
                    assert residual[A] >= max(F) >= eta / len(F)
                    witness = True
        assert witness == (A not in survival)
        assert (residual[A] == 0) == (A in survival)
    tau = min(eta ** (n - 2) / 2, eta / 2 ** (n - 1))
    assert set(infer(p, n, tau)["clades"]) == set(survival)


# Include unobserved clades and zero buckets.
for n in range(3, 7):
    alltrees = rooted_trees(tuple(range(n)))
    for replicate in range(5):
        chosen = R.sample(alltrees, min(len(alltrees), replicate + 1))
        weights = [R.randrange(1, 8) for _ in chosen]
        den = sum(weights)
        p = {}
        for t, w in zip(chosen, weights):
            for c in clades(t):
                p[c] = p.get(c, Q(0)) + Q(w, den)
        for A in range(1, (1 << n) - 1):
            if A.bit_count() < 2:
                continue
            sparse, _, additions, buckets = invariant_range(p, A)
            assert sparse == dense_residual(p, A, n)
            assert additions <= len(p) * n
            assert buckets <= len(p)
        for tau in [Q(0), Q(1, 10), Q(1, 3), Q(1)]:
            result = infer(p, n, tau)
            assert set(result["clades"]) == dense_estimator(p, n, tau)
            assert result["coordinate_additions"] <= len(p) ** 2 * n
            assert all(
                compatible(a, b) for a in result["clades"] for b in result["clades"]
            )
            hierarchy_newick(result["clades"], [str(i) for i in range(n)])
        counts["sparse_profiles"] += 1

# Screen all labelled quartets and the five-taxon shapes.
models = []
for T in rooted_trees((0, 1, 2, 3)):
    true = sorted(clades(T))
    for rates in product([Q(1, 3), Q(3, 4)], repeat=2):
        models.append((T, dict(zip(true, rates)), 4))
shapes = [((((0, 1), 2), 3), 4), (((0, 1), (2, 3)), 4), (((0, 1), 2), (3, 4))]
for T in shapes:
    true = sorted(clades(T))
    for rates in product([Q(1, 3), Q(2, 3)], repeat=3):
        models.append((T, dict(zip(true, rates)), 5))
models.append(((((0, 1), 2), 3), {3: Q(256, 265), 7: Q(15, 16)}, 4))
for T, survival, n in models:
    law = species_distribution(T, survival)
    assert sum(law.values()) == 1 and min(law.values()) > 0
    p = marginals(law)
    true = clades(T)
    residual = {A: invariant_range(p, A)[0] for A in p}
    for A in true:
        assert residual[A] == 0
    for A in p:
        if A not in true:
            assert p[A] <= Q(1, 3)
    check_star(law, survival, p, residual, n)
    gap = min(residual[A] for A in p if A not in true)
    tau = min(gap / 3, min(p[A] for A in true) / 2)
    assert set(infer(p, n, tau)["clades"]) == true
    counts["msc_models"] += 1
    counts["msc_gene_outcomes"] += len(law)

# Positive-branch, exact MSC witness in the published too-greedy regime.
T = (((0, 1), 2), 3)
law = species_distribution(T, {3: Q(4, 5), 7: Q(19, 20)})
p = marginals(law)
assert p[3] == Q(35141, 90000)
assert p[7] == Q(4553, 20000)
assert p[12] == Q(41059, 180000)
assert p[11] == Q(19, 100)
greedy = set()
for c in sorted(p, key=lambda c: (-p[c], c)):
    if all(compatible(c, d) for d in greedy):
        greedy.add(c)
assert greedy == {3, 12}
assert set(infer(p, 4, Q(1, 100))["clades"]) == {3, 7}
gap = min(invariant_range(p, A)[0] for A in p if A not in {3, 7})
assert gap == Q(753, 20000)
D = lcm(*(v.denominator for v in law.values()))
example = {
    "taxa": ["a", "b", "c", "d"],
    "frequencies": [
        {"clade": ["abcd"[i] for i in range(4) if c & (1 << i)], "frequency": str(p[c])}
        for c in sorted(p)
    ],
}
assert example == json.loads((ROOT / "checks/example.json").read_text())
counts["greedy_witness"] = {
    "survivals": ["4/5", "19/20"],
    "tolerance": "1/100",
    "false_clade_gap": str(gap),
    "greedy": sorted(greedy),
    "hybrid": [3, 7],
    "integer_profile_size": D,
    "gene_counts": {repr(t): int(v * D) for t, v in law.items()},
}
# Exact full test dependence is allowed by the finite moment bound.
for _ in range(100):
    nw, nj = R.randrange(1, 8), R.randrange(1, 6)
    w = [R.randrange(1, 10) for _ in range(nw)]
    w = [Q(v, sum(w)) for v in w]
    err = [[Q(R.randrange(-20, 21), 9) for _ in range(nj)] for _ in range(nw)]
    tau = Q(R.randrange(1, 20), 10)
    mass = sum(w[i] for i in range(nw) if max(map(abs, err[i])) > tau)
    budget = sum(w[i] * err[i][j] ** 2 for i in range(nw) for j in range(nj))
    assert tau**2 * mass <= budget
    counts["moment_inequalities"] += 1

# Sharp unit l1 Lipschitz constant and conservative handling of conflicting anchors.
assert abs(direct_score({5: Q(1, 10)}, 3, 4, 1, 2)) == Q(1, 10)
assert infer({3: Q(1), 5: Q(1)}, 4, Q(0))["clades"] == []
# Large sparse table verifies no hidden powerset enumeration in the implementation.
n = 2000
p = {(1 << j) - 1: Q(1) for j in range(2, n)}
r = infer(p, n, Q(1, 100))
assert len(r["clades"]) == n - 2 and r["coordinate_additions"] == 0
labels = [str(i) for i in range(n)]
rendered = hierarchy_newick(r["clades"], labels)
assert rendered.count("(") == n - 1 and rendered.endswith(";")
tree = labels[0]
for a in labels[1:]:
    tree = [tree, a]
assert summarize(labels, [tree]) == p
assert hierarchy_newick([3, 7], ["a", "b", "c", "d"]) == "((('a','b'),'c'),'d');"
assert hierarchy_newick([], ["it's", "x,y", "z"]) == "('it''s','x,y','z');"
check_comparisons()
counts["large_anchor_taxa"] = n
print(json.dumps({k: v for k, v in counts.items() if k != "greedy_witness"}, indent=2))
