"""Independent literal and finite-packing checks."""
from itertools import combinations, product
from math import inf
from random import Random

from packing import (PAIR_POSITIONS, RELATIONS, compare, fixed_pivot, interval,
                     lazy_pack, pack, pair, triple_gain, witness_bound)


def literal_paths(sizes):
    if not any(sizes):
        yield ()
        return
    active = [i for i, size in enumerate(sizes) if size]
    for number in range(1, len(active) + 1):
        for mask in combinations(active, number):
            rest = tuple(size - (i in mask) for i, size in enumerate(sizes))
            for suffix in literal_paths(rest):
                yield (mask,) + suffix


def literal_data(rows, path):
    positions = [0] * len(rows)
    times = [[] for _ in rows]
    total = 0
    for column, moving in enumerate(path):
        symbols = [None] * len(rows)
        for i in moving:
            times[i].append(column)
            symbols[i] = rows[i][positions[i]]
            positions[i] += 1
        total += sum(a != b for a, b in combinations(symbols, 2))
    return total, times


def projection(path, a, b):
    return [(int(a in column), int(b in column)) for column in path
            if a in column or b in column]


def check_pair_orders(rng):
    comparisons = 0
    for _ in range(120):
        rows = tuple("".join(rng.choice("ACG") for _ in range(rng.randrange(1, 6)))
                     for _ in range(2))
        pp = pair(*rows)
        literal = [literal_data(rows, path) for path in literal_paths(tuple(map(len, rows)))]
        assert pp.optimum == min(cost for cost, _ in literal)
        for i, j in product(range(len(rows[0])), range(len(rows[1]))):
            for relation in (-1, 0, 1):
                best = min((cost for cost, ts in literal
                            if compare(ts[0][i], ts[1][j]) == relation), default=inf)
                assert pp.regret(i + 1, j + 1, relation) == best - pp.optimum
                comparisons += 1
    print(f"{comparisons} exact pair order costs on 120 literal grids")


def check_triple_intervals(rng):
    path_count = 0
    for k in range(72):
        rows = tuple("".join(rng.choice("AC") for _ in range(rng.randrange(4)))
                     for _ in range(3))
        data = dict(zip(PAIR_POSITIONS, [pair(rows[i], rows[j]) for i, j in PAIR_POSITIONS]))
        pp = [data[e] for e in PAIR_POSITIONS]
        paths = [(path, literal_data(rows, path)[0])
                 for path in literal_paths(tuple(map(len, rows)))]
        path_count += len(paths)
        constant = sum(p.optimum for p in pp)
        exact = min(cost for _, cost in paths) - constant
        assert exact == triple_gain(rows, pp)
        lower, upper = interval(rows, pp)
        low2, up2 = interval(rows, pp, refine_gaps=True)
        assert lower == low2 <= exact <= up2 <= upper
        if k < 24:
            for pivot in range(3):
                restrictions = {e: p.path for e, p in data.items() if pivot in e}
                brute = min(cost for path, cost in paths
                            if all(projection(path, *e) == required
                                   for e, required in restrictions.items()))
                assert brute - constant == fixed_pivot(pivot, rows, data, True)[0]
    print(f"72 exact triple intervals and 72 pivot restrictions over {path_count} literal paths")


def check_witnesses():
    def pair_tables(rows):
        return [pair(rows[i], rows[j]) for i, j in PAIR_POSITIONS]

    a, b = ("A", "AC", "CAA"), ("A", "AC", "CCA")
    for rows, gain in ((a, 0), (b, 1)):
        data = pair_tables(rows)
        assert tuple(map(len, rows)) == (1, 2, 3)
        assert [p.optimum for p in data] == [1, 2, 2]
        assert interval(rows, data) == (gain, gain)

    rows = ("A", "C", "AAC")
    w = (1, 1, 2)
    pp = pair_tables(rows)
    eq_only = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0), (1, 1, 1))
    relaxed = min(sum(pp[k].regret(w[i], w[j], 0) if not different else
                      min(pp[k].regret(w[i], w[j], -1), pp[k].regret(w[i], w[j], 1))
                      for k, ((i, j), different) in enumerate(zip(PAIR_POSITIONS, pattern)))
                  for pattern in eq_only)
    assert len(RELATIONS) == 13
    assert relaxed == 0 and witness_bound(pp, w) == triple_gain(rows, pp) == 1


def feasible_sets(triples):
    if not triples:
        yield frozenset()
        return
    t, *others = triples
    yield from feasible_sets(others)
    subproblem = [other for other in others if len(set(t) & set(other)) <= 1]
    for rest in feasible_sets(subproblem):
        yield rest | {t}


def check_robust_certificate(rng):
    triples = list(combinations(range(5), 3))
    feasible = list(feasible_sets(triples))
    completions = 0
    for case in range(24):
        bounds = {t: (a, a + int(rng.random() < 0.48))
                  for t in triples for a in [rng.randrange(5)]}
        true = {t: rng.choice(ends) for t, ends in bounds.items()}
        p, value_range, regret, queried = lazy_pack(bounds, true.__getitem__, limit=case % 3)
        observed = {t: (true[t], true[t]) if t in queried else bounds[t] for t in triples}
        worst = 0
        for realization in product(*(sorted(set(observed[t])) for t in triples)):
            weight = dict(zip(triples, realization))
            actual = sum(weight[t] for t in p)
            opt = max(sum(weight[t] for t in q) for q in feasible)
            assert pack(weight)[0] == opt
            assert value_range[0] <= actual <= value_range[1]
            worst = max(worst, opt - actual)
            completions += 1
        assert worst == regret
    print(f"24 robust stopping certificates over {completions} endpoint completions")


def check_larger_packing():
    rng = Random(20261203)
    count = calls = positive = pinned = 0
    for _ in range(8):
        rows = ["".join(rng.choice("ACGT") for _ in range(10)) for _ in range(8)]
        pairs = {t: pair(rows[t[0]], rows[t[1]]) for t in combinations(range(len(rows)), 2)}
        triples = list(combinations(range(len(rows)), 3))
        data = {t: [pairs[e] for e in combinations(t, 2)] for t in triples}
        bounds = {t: interval([rows[i] for i in t], data[t]) for t in triples}
        gain = {t: triple_gain([rows[i] for i in t], data[t]) for t in triples}
        assert all(lo <= gain[t] <= high for t, (lo, high) in bounds.items())
        incumbent, _, regret, transcript = lazy_pack(bounds, gain.__getitem__)
        actual = sum(gain[t] for t in incumbent)
        assert regret == 0 and actual == pack(gain)[0]
        calls += len(transcript)
        count += len(triples)
        positive += sum(a > 0 for a, _ in bounds.values())
        pinned += sum(a == b for a, b in bounds.values())
    assert calls == 111
    print(f"8 seeded packings, {calls}/{count} exact gain queries, "
          f"{pinned} pinned and {positive} positive intervals before queries")


if __name__ == "__main__":
    rng = Random(1720)
    check_pair_orders(rng)
    check_triple_intervals(rng)
    check_witnesses()
    check_robust_certificate(rng)
    check_larger_packing()
