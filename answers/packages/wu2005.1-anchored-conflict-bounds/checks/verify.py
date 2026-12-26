"""Independently check quartet fragment bounds and exact search."""

import argparse
from itertools import combinations, product
from math import inf
import random

from forest import (
    PANEL_ROWS, PanelForest, anchored_panels, exact_budgeted, quartet_slots,
    restrict_anchor, select_forest, unit_costs,
)


def trees(n):
    """Generate all unrooted binary leaf-labeled trees by edge insertion."""
    result = [((0, n), (1, n), (2, n))]
    for x in range(3, n):
        center = n + x - 2
        result = [t[:i] + t[i + 1:] + ((u, center), (v, center), (x, center))
                  for t in result for i, (u, v) in enumerate(t)]
    return result


def profile(n, edges):
    """Independent oracle based on unweighted leaf distances."""
    adjacency = [[] for _ in range(2 * n - 2)]
    for a, b in edges:
        adjacency[a].append(b)
        adjacency[b].append(a)
    dist = []
    for i in range(n):
        d = [-1] * len(adjacency)
        d[i] = 0
        order = [i]
        for u in order:
            for v in adjacency[u]:
                if d[v] < 0:
                    order.append(v)
                    d[v] = d[u] + 1
        dist.append(d[:n])
    result = []
    for a, b, c, d in quartet_slots(range(n)):
        pair_sums = (dist[a][b] + dist[c][d], dist[a][c] + dist[b][d],
                     dist[a][d] + dist[b][c])
        result.append(pair_sums.index(min(pair_sums)))
    return tuple(result)


def score(costs, candidate):
    return sum(row[t] for row, t in zip(costs, candidate))


def literal_forest(nslots, panels, costs):
    best = inf
    pinned = [[inf] * 3 for _ in range(nslots)]
    for pattern_rows in product(PANEL_ROWS, repeat=len(panels)):
        assignment = {}
        for panel, row in zip(panels, pattern_rows):
            if any(i in assignment and assignment[i] != t for i, t in zip(panel, row)):
                break
            assignment.update(zip(panel, row))
        else:
            cost = sum(costs[i][assignment[i]] if i in assignment else min(row)
                       for i, row in enumerate(costs))
            if cost == inf:
                continue
            best = min(best, cost)
            for i, row in enumerate(costs):
                if i in assignment:
                    t = assignment[i]
                    pinned[i][t] = min(pinned[i][t], cost)
                else:
                    for t, v in enumerate(row):
                        pinned[i][t] = min(pinned[i][t], cost - min(row) + v)
    return best, list(map(tuple, pinned))


def small():
    rng = random.Random(2005)
    p5 = [profile(5, e) for e in trees(5)]
    assert set(p5) == set(PANEL_ROWS)
    forest = PanelForest(5, [(0, 1, 2, 3, 4)])
    all_assignments = tuple(product(range(3), repeat=5))
    for q in all_assignments:
        costs = unit_costs(q)
        optimum = min(score(costs, p) for p in p5)
        assert forest.bounds(costs) == literal_forest(5, forest.panels, costs)
        got, witness = exact_budgeted(5, 0, costs, 4, forest)
        assert got == optimum == score(costs, witness)
        # Exhaustively confirm conditional support, including threshold equality.
        for j in range(5):
            for t in range(3):
                assert forest.bounds(costs)[1][j][t] == min(
                    score(costs, p) for p in p5 if p[j] == t
                )

    n = 6
    m = len(quartet_slots(range(n)))
    p6 = [profile(n, e) for e in trees(n)]
    cases = 0
    for _ in range(36):
        observed = rng.choices(range(3), k=m)
        anchor = rng.randrange(n)
        panels = select_forest(n, anchor, observed)
        forest = PanelForest(m, panels)
        costs = [tuple(rng.randrange(6) if rng.random() > 0.14 else inf for _ in range(3))
                 for _ in range(m)]
        assert forest.bounds(costs) == literal_forest(m, panels, costs)
        optimum = min(score(costs, p) for p in p6)
        got, witness = exact_budgeted(n, anchor, costs, 90, forest)
        assert got == optimum
        if got < inf:
            assert witness in p6 and score(costs, witness) == optimum
            assert exact_budgeted(n, anchor, costs, optimum - 1, forest) == (inf, None)
        for q in (rng.choice(p6), tuple(observed)):
            anchored = [anchor in Q for Q in quartet_slots(range(n))]
            restricted = [tuple((t != q[j]) if (not anchored[j] or t == q[j]) else inf
                                for t in range(3)) for j in range(m)]
            matches = [p for p in p6 if all(x == y or not flag
                                          for x, y, flag in zip(p, q, anchored))]
            got, witness = restrict_anchor(n, anchor, restricted)
            assert len(matches) <= 1
            if matches:
                assert witness == matches[0] and got == score(restricted, witness)
            else:
                assert (got, witness) == (inf, None)
        cases += 1

    print(f"Checked 15 compatible five-taxon profiles, {len(all_assignments)} input tables, "
          f"and {cases} weighted six-taxon instances.")
    print("Exhaustive forest costs and pinned costs, anchored completion, "
          "exact optimum and cutoff rejection agree.")


def fixture_50():
    n = 50
    anchor = 0
    keys = quartet_slots(range(n))
    slots = {q: i for i, q in enumerate(keys)}
    # Increasing labels along an unrooted caterpillar give state 0 for all quartets.
    observed = [0] * len(keys)
    corrupted = [
        (a, a + 1, a + 2, a + 3) for a in range(1, n - 3, 4)
    ]
    for q in corrupted:
        observed[slots[q]] = 1
    panels = select_forest(n, anchor, observed)
    forest = PanelForest(len(keys), panels)
    optimum_relaxed, marginals = forest.bounds(unit_costs(observed))
    assert optimum_relaxed == len(corrupted)
    # The original zero-state caterpillar attains the same score, so no search is needed.
    forced = sum(sum(v <= optimum_relaxed for v in row) == 1 for row in marginals)
    print(f"{n} taxa, {len(keys)} quartet slots, {len(panels)} retained factors, "
          f"proved optimum {optimum_relaxed}, {forced} locally fixed slots.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixture-50", action="store_true")
    args = parser.parse_args()
    if args.fixture_50:
        fixture_50()
    else:
        small()
