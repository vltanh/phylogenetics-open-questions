"""Check the finite reductions against an independently generated binary DAG oracle."""

import json
from itertools import combinations
from pathlib import Path
from random import Random

from completion import branches, key, needs_capacity, refinements, solve_pivots
from components import assemble, build, laminar, reduce_anchors, solve, undominated
from examples import cherries, fans
from oracle import answer, networks, read_host, switch_clusters


def checked(witness, taxa, profile, k):
    families = switch_clusters(witness, taxa)
    assert answer([families], profile)
    assert read_host(profile, families)
    rank = len(witness[2]) + 1 - len(witness[1])
    assert rank <= k
    return rank


def audit(n, rng):
    taxa = frozenset(range(n))
    raw = []
    generated = []
    for r in range(3):
        choices = set()
        count = 0
        for w in networks(n, r):
            assert len(w[2]) + 1 - len(w[1]) == r
            choices.add(switch_clusters(w, taxa))
            count += 1
        raw.append(choices)
        generated.append(count)
    full = set().union(*raw[0])
    rows = sorted(
        {
            frozenset(s)
            for t in full
            for i in range(len(t) + 1)
            for s in combinations(t, i)
        },
        key=key,
    )
    for t in rows:
        assert refinements(taxa, t) == {u for u in full if t <= u}

    oracle = [set.union(*raw[: k + 1]) for k in range(3)]
    # Each row is matched by a set of networks, so a profile query is set intersection.
    masks = []
    for family in oracle:
        index = {row: 0 for row in rows}
        for i, choices in enumerate(family):
            for row in rows:
                if any(row <= u for u in choices):
                    index[row] |= 1 << i
        masks.append(index)

    def eligible(k, p):
        bits = -1
        for t in p:
            bits &= masks[k][t]
        return bool(bits)

    profiles = [
        p for size in range(1, min(3, len(rows)) + 1) for p in combinations(rows, size)
    ]
    if n == 4:
        profiles.extend(
            tuple(rng.sample(rows, rng.randrange(4, 8))) for _ in range(160)
        )
    comparisons = 0
    saturated = 0
    for p in profiles:
        low = next((k for k in range(3) if eligible(k, p)), None)
        assert all(laminar(a, b) for t in p for a, b in combinations(t, 2))
        for k in range(3):
            expect = eligible(k, p)
            reduced = reduce_anchors(taxa, p, k)
            assert expect == (reduced is not None and eligible(k, reduced)), (p, k)
            result = solve(taxa, p, k)
            assert (result is not None) == expect, (p, k)
            if result:
                assert checked(result, taxa, p, k) == low
            comparisons += 1
            if needs_capacity(taxa, p, k):
                leaves = list(branches(taxa, p, p, k))
                assert all(len(q) <= 2**k + 1 for q in leaves)
                for r in range(k + 1):
                    assert eligible(r, p) == any(eligible(r, q) for q in leaves)
                saturated += 1
    return {
        "binary_trees": len(full),
        "generated_by_rank": generated,
        "distinct_switching_sets_by_rank": [len(a) for a in raw],
        "solver_budget_tests": comparisons,
        "capacity_tests": saturated,
    }


def examples():
    taxa = frozenset(range(4))
    coupling = cherries()
    assert solve(taxa, coupling, 1) is None
    relaxed = [frozenset({c}) for row in coupling for c in row]
    assert checked(solve(taxa, relaxed, 1), taxa, relaxed, 1) == 1
    assert checked(solve(taxa, coupling, 2), taxa, coupling, 2) == 2
    # Unresolved rows requiring distinct refinements.
    pivots = {frozenset({frozenset({0, i})}) for i in (1, 2, 3)}
    assert needs_capacity(taxa, pivots, 2)
    assert checked(solve_pivots(taxa, pivots, pivots, 2), taxa, pivots, 2) == 2
    mtested = [4, 7, 15]
    for m in mtested:
        taxa, profile, pivots, w = fans(m)
        assert len(undominated(profile)) == len(profile)
        assert all(len(t) < len(taxa) - 2 for t in profile)
        assert all(len(t) == len(taxa) - 3 for t in pivots)
        assert needs_capacity(taxa, pivots, 2)
        assert checked(w, taxa, profile, 2) == 2
        choices = switch_clusters(w, taxa)
        assert any(
            answer([choices], leaf) for leaf in branches(taxa, profile, pivots, 2)
        )
        assert len(choices) == 3
    return {"coupled_optimum": 2, "relaxed_optimum": 1, "fan_sizes": mtested}


def boundary():
    # Sibling slots can coalesce after contraction.
    pair = frozenset({0, 1})
    w = assemble(pair, [(2, 3), (0, 1)], [(2, 3)])
    assert checked(w, pair, [frozenset()], 0) == 0
    # A one-slot component may feed a further reticulation.
    w = assemble(pair, [((2, 3), 5), 4, (0, 1)], [(2, 3), (4, 5)])
    assert checked(w, pair, [frozenset()], 0) == 0
    assert build({0, 1, 2}, {(0, 1, 2), (1, 2, 0)}) is None
    assert build({0, 1, 2, 3}, {(0, 1, 2), (1, 2, 0)}) is None
    triplets = frozenset(range(3))
    rows = [frozenset({triplets - {j}}) for j in triplets]
    assert checked(solve(triplets, rows, 2), triplets, rows, 2) == 2
    renamed = frozenset({0, 2**82, 10**113})
    row = frozenset({frozenset({0, 2**82})})
    assert checked(solve(renamed, [row, row, frozenset()], 0), renamed, [row], 0) == 0
    for bad in [
        ((), [()], 0),
        (pair, [], 1),
        (pair, [()], -1),
        ({-1, 2}, [()], 0),
        (triplets, [[(0,)]], 1),
        (triplets, [[(0, 1, 2)]], 1),
        (triplets, [[(1, 3)]], 1),
        (triplets, [[(0, 1), (1, 2)]], 2),
    ]:
        try:
            solve(*bad)
        except ValueError:
            continue
        raise AssertionError(bad)


def run():
    rng = Random(42)
    boundary()
    return {
        "dag_oracle": {str(n): audit(n, rng) for n in (1, 2, 3, 4)},
        "examples": examples(),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without optimization to enable assertions")
    report = run()
    print(json.dumps(report, sort_keys=True, indent=2))
    assert report == json.loads(Path(__file__).with_name("results.json").read_text())
