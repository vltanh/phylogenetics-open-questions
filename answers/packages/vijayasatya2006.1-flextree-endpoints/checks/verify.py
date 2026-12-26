"""Cross-check endpoint optimization against literal genotype phases and trees."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import prod
from random import Random

from endpoints import Infeasible, flex_domains, haplotype_masks, solve


def genotype(x, y, n):
    return tuple(2 if bool((x ^ y) & (1 << j)) else int(bool(x & (1 << j)))
                 for j in range(n))


def phases(row):
    h = sum(1 << i for i, g in enumerate(row) if g == 2)
    a = sum(1 << i for i, g in enumerate(row) if g == 1)
    first = h
    while True:
        other = h ^ first
        if first <= other:
            yield (a | first, a | other)
        if not first:
            return
        first = (first - 1) & h


def literal_phasing(rows):
    n = len(rows[0])
    best = 2 * len(rows) + 1
    for option in product(*(tuple(phases(row)) for row in rows)):
        haplotypes = set(h for pair in option for h in pair)
        supported = [{h for h in haplotypes if h & (1 << j)} for j in range(n)]
        if all(not (x & y) or x <= y or y <= x for x, y in combinations(supported, 2)):
            best = min(best, len(haplotypes))
    return None if best > 2 * len(rows) else best


def literal_trees(rows, allowed):
    best = 2 * len(rows) + 1
    for options in product(*(allowed[i] for i in range(1, len(rows[0]) + 1))):
        h = haplotype_masks((None,) + options)
        genotypes = {genotype(x, y, len(rows[0])): (x, y)
                     for x, y in combinations_with_replacement(h, 2)}
        if all(row in genotypes for row in rows):
            best = min(best, len({x for row in rows for x in genotypes[row]}))
    return None if best > 2 * len(rows) else best


def ordered(rows):
    n = len(rows[0])
    dosage = (0, 2, 1)
    order = sorted(range(n), key=lambda i: -sum(dosage[row[i]] for row in rows))
    return [tuple(row[i] for i in order) for row in rows]


def value(rows, allowed=None):
    try:
        result = solve(rows, allowed)
    except Infeasible:
        return None
    masks = haplotype_masks(result.parents)
    unique = list(dict.fromkeys(rows))
    for row, pair in zip(unique, result.row_ends):
        assert row == genotype(*(masks[i] for i in pair), len(row))
    return len(result.haplotypes)


def verify():
    checks = Counter()
    rng = Random(4466)
    for n in range(1, 6):
        for _ in range(65):
            count = rng.randint(1, 5)
            random_rows = [tuple(rng.choices((0, 1, 2), k=n)) for _ in range(count)]
            true_tree = [None] + [rng.randrange(i) for i in range(1, n + 1)]
            states = haplotype_masks(true_tree)
            generated = [genotype(rng.choice(states), rng.choice(states), n) for _ in range(count)]
            for raw in (random_rows, generated):
                rows = ordered(raw)
                expected = literal_phasing(rows)
                assert value(rows) == expected
                checks["literal phasing comparisons including infeasibility"] += 1
                checks["feasible problems"] += expected is not None
                narrowed = {i: tuple(p for p in range(i) if rng.randrange(3))
                            for i in range(1, n + 1)}
                assert value(rows, narrowed) == literal_trees(rows, narrowed)
                checks["restricted-parent optimum checks"] += 1

    independent = 45
    rows = []
    columns = ([{"parent": 0} for _ in range(independent)] +
               [{"parent": i + 1} for i in range(independent)] +
               [{"f_parents": [independent + i + 1, i + 1]} for i in range(independent)])
    for k in range(independent):
        row = [0] * (3 * independent)
        row[k], row[k + independent], row[k + 2 * independent] = 1, 2, 2
        rows.append(tuple(row))
        row[k + independent], row[k + 2 * independent] = 1, 0
        rows.append(tuple(row))
    allowed = flex_domains(columns, {})
    result = solve(rows, allowed)
    assert len(result.haplotypes) == 2 * independent
    assert result.components == (1,) * independent
    print("Independent binary choices, optimum and visits",
          prod(map(len, allowed.values())), 2 * independent, result.visits)

    rows = [(1, 1, 0, 0, 0, 0),
            (1, 2, 2, 2, 0, 0),
            (1, 2, 0, 2, 2, 0),
            (1, 2, 2, 0, 0, 2)]
    columns = [{"parent": 0}, {"parent": 1}] + [{"partition": "1"}] * 4
    allowed = flex_domains(columns, {"1": {"parents": [2, 1]}})
    assert value(rows, allowed) == literal_trees(rows, allowed) == literal_phasing(rows) == 5
    parents = solve(rows, allowed).parents
    assert parents[3] == parents[5] and parents[4] == parents[6] and parents[3] != parents[4]
    checks["partition-shaped example"] += 1

    columns = [{"parent": 0}, {"f_parents": [1, 0]},
               {"parent": 2}, {"f_parents": [3, None]}]
    assert flex_domains(columns, {})[4] == {0, 1, 3}
    checks["deferred f-parent example"] += 1
    columns = [{"parent": 0}, {"f_parents": [1, 0]}, {"parent": 2},
               {"partition": "1"}, {"partition": "1"}, {"f_parents": [5, None]}]
    assert flex_domains(columns, {"1": {"parents": [3, 1]}})[6] == {0, 1, 3, 5}

    rows = [(0, 1, 0, 2), (0, 2, 2, 0), (1, 0, 0, 0)]
    assert value(rows) == literal_phasing(rows) == 4
    try:
        solve(rows, additionally_forced=(0,))
    except ValueError as exc:
        assert "absent from the optimal tree" in str(exc)
    else:
        raise AssertionError("an unsupported endpoint changed the optimum")
    try:
        solve([(0,)], allowed={1: (1,)})
    except ValueError as exc:
        assert "strictly precede" in str(exc)
    else:
        raise AssertionError("a cyclic parent was accepted")
    print(dict(checks))


if __name__ == "__main__":
    verify()
