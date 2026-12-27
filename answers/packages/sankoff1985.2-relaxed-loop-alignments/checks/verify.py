"""Compare the paper's recurrences with flat-fold enumeration and constrained columns."""
from functools import cache
from itertools import product
from math import inf
from random import Random


def arc_positions(start, stop):
    return ((a, b) for a in range(start, stop) for b in range(a + 1, stop + 1))


def shifted(positions, offset):
    return tuple(p + offset for p in positions)


def strictly_inside(inner, outer):
    return outer[0] < inner[0] < inner[1] < outer[1]


def column_moves(rows):
    return tuple(mask for mask in product((0, 1), repeat=rows) if any(mask))


def column_cost(chars):
    return sum(
        (u != v) * (2 if u is None or v is None else 1)
        for i, u in enumerate(chars)
        for v in chars[i + 1 :]
    )


class Energies:
    def __init__(self, size, rng):
        arcs = tuple(arc_positions(1, size))
        self.hairpin = {arc: rng.randint(-6, 5) for arc in arcs}
        self.unary = {
            (outer, inner): rng.randint(-7, 6)
            for outer in arcs
            for inner in arcs
            if strictly_inside(inner, outer)
        }
        self.initiation = {arc: rng.randint(-12, 4) for arc in arcs}
        self.pair = {arc: rng.randint(-5, 5) for arc in arcs}
        self.gap = {
            (i, j): rng.randint(-3, 5)
            for i in range(1, size + 1)
            for j in range(i, size + 1)
        }
        self.empty = rng.randint(-3, 3)

    def gap_cost(self, a, b):
        return self.empty if a > b else self.gap[a, b]


def solve(rows, energies):
    size = tuple(map(len, rows))
    moves = column_moves(len(rows))
    arcs = [tuple(arc_positions(1, n)) for n in size]
    enclosed = [
        {outer: (outer, *(arc for arc in row_arcs if strictly_inside(arc, outer))) for outer in row_arcs}
        for row_arcs in arcs
    ]

    @cache
    def edit(start, end):
        if all(a > b for a, b in zip(start, end)):
            return 0
        best = inf
        for advance in moves:
            if any(step and a > b for step, a, b in zip(advance, start, end)):
                continue
            chars = tuple(row[a - 1] if step else None for row, a, step in zip(rows, start, advance))
            rest = tuple(a + step for a, step in zip(start, advance))
            best = min(best, column_cost(chars) + edit(rest, end))
        return best

    def both_columns(a, b):
        return column_cost(tuple(row[i - 1] for row, i in zip(rows, a))) + column_cost(
            tuple(row[j - 1] for row, j in zip(rows, b))
        )

    @cache
    def chain(t, outer, last):
        if outer == last:
            return 0
        cost = energies[t]
        return min(
            (
                cost.unary[outer, child] + chain(t, child, last)
                for child in enclosed[t][outer]
                if child != outer and (child == last or strictly_inside(last, child))
            ),
            default=inf,
        )

    @cache
    def hairpin(t, outer):
        return min(chain(t, outer, last) + energies[t].hairpin[last] for last in enclosed[t][outer])

    @cache
    def wrapper(t, outer, i, j):
        cost = energies[t]
        return min(
            (
                chain(t, outer, last)
                + cost.initiation[last]
                + cost.gap_cost(last[0] + 1, i - 1)
                + cost.gap_cost(j + 1, last[1] - 1)
                for last in enclosed[t][outer]
                if last[0] < i <= j < last[1]
            ),
            default=inf,
        )

    def child_cost(a, b):
        return fold(a, b) + sum(cost.pair[i, j] for cost, i, j in zip(energies, a, b))

    @cache
    def two_or_more(i, j):
        best = inf
        breaks = [tuple(arc_positions(a + 1, b - 1)) for a, b in zip(i, j)]
        for cuts in product(*breaks):
            v, w = tuple(zip(*cuts))
            gap = tuple((a + 1, b - 1) for a, b in zip(v, w))
            internal = sum(cost.gap_cost(a, b) for cost, (a, b) in zip(energies, gap))
            best = min(
                best,
                one_or_more(i, v) + edit(shifted(v, 1), shifted(w, -1)) + internal + child_cost(w, j),
            )
        return best

    @cache
    def one_or_more(i, j):
        return min(child_cost(i, j), two_or_more(i, j))

    @cache
    def fold(a, b):
        best = sum(hairpin(t, arc) for t, arc in enumerate(zip(a, b)))
        best += edit(shifted(a, 1), shifted(b, -1))
        for children in product(*(tuple(arc_positions(i + 1, j - 1)) for i, j in zip(a, b))):
            i, j = tuple(zip(*children))
            inside = two_or_more(i, j)
            if inside == inf:
                continue
            wrap = sum(wrapper(t, arc, first, last) for t, (arc, first, last) in enumerate(zip(zip(a, b), i, j)))
            best = min(best, inside + wrap + edit(shifted(a, 1), shifted(i, -1)) + edit(shifted(j, 1), shifted(b, -1)))
        return both_columns(a, b) + best

    @cache
    def exterior(e):
        best = edit(shifted(e, 1), size)
        for roots in product(*(tuple(arc_positions(p + 1, n)) for p, n in zip(e, size))):
            a, b = tuple(zip(*roots))
            best = min(best, edit(shifted(e, 1), shifted(a, -1)) + fold(a, b) + exterior(b))
        return best

    return exterior((0,) * len(rows))


@cache
def all_folds(lo, hi):
    if lo > hi:
        return ((),)
    out = list(all_folds(lo + 1, hi))
    for j in range(lo + 1, hi + 1):
        for inside, after in product(all_folds(lo + 1, j - 1), all_folds(j + 1, hi)):
            out.append(((lo, j), *inside, *after))
    return tuple(out)


def energy_and_anchors(fold, energies):
    children = {arc: [] for arc in fold}
    ancestors = {}
    for arc in fold:
        possible = [p for p in fold if strictly_inside(arc, p)]
        if possible:
            parent = min(possible, key=lambda p: p[1] - p[0])
            ancestors[arc] = parent
            children[parent].append(arc)
    total = 0
    marked = []
    for arc in fold:
        if arc not in ancestors or len(children[ancestors[arc]]) > 1:
            marked.append(arc)
        descendants = sorted(children[arc])
        if not descendants:
            total += energies.hairpin[arc]
        elif len(descendants) == 1:
            total += energies.unary[arc, descendants[0]]
        else:
            total += energies.initiation[arc]
            prev = arc[0]
            for i, j in descendants:
                total += energies.pair[i, j] + energies.gap_cost(prev + 1, i - 1)
                prev = j
            total += energies.gap_cost(prev + 1, arc[1] - 1)
    endpoints = tuple(sorted(p for arc in marked for p in arc))
    shape = tuple((endpoints.index(a), endpoints.index(b)) for a, b in marked)
    return total, shape, endpoints


def brute(rows, energies):
    sizes = tuple(map(len, rows))
    moves = column_moves(len(rows))
    options = []
    for size, costs in zip(sizes, energies):
        by_shape = {}
        for fold in all_folds(1, size):
            cost, shape, marks = energy_and_anchors(fold, costs)
            if cost == inf:
                continue
            group = by_shape.setdefault(shape, {})
            group[marks] = min(cost, group.get(marks, inf))
        options.append(by_shape)
    best = inf
    evaluations = 0
    for shape in set.intersection(*(set(group) for group in options)):
        for alternatives in product(*(group[shape].items() for group in options)):
            marks, fold_costs = tuple(zip(*alternatives))
            ranks = [{p: rank for rank, p in enumerate(row)} for row in marks]

            @cache
            def align(positions):
                if positions == sizes:
                    return 0
                value = inf
                for move in moves:
                    after = tuple(x + step for x, step in zip(positions, move))
                    if any(p > size for p, size in zip(after, sizes)):
                        continue
                    used = [look.get(p) if step else None for look, p, step in zip(ranks, after, move)]
                    numeric = [k for k in used if k is not None]
                    if numeric and (len(numeric) != len(rows) or len(set(numeric)) != 1):
                        continue
                    chars = tuple(row[p - 1] if step else None for row, p, step in zip(rows, after, move))
                    value = min(value, column_cost(chars) + align(after))
                return value

            best = min(best, sum(fold_costs) + align((0,) * len(rows)))
            evaluations += 1
    return best, evaluations


def check_relaxation_example():
    fold_a = ((1, 16), (3, 8))
    fold_b = ((1, 16), (10, 15))
    energies = Energies(16, Random(2))
    _, shape_a, anchors_a = energy_and_anchors(fold_a, energies)
    _, shape_b, anchors_b = energy_and_anchors(fold_b, energies)
    assert shape_a == shape_b and anchors_a == anchors_b == (1, 16)
    a_hairpin, b_hairpin = set(range(4, 8)), set(range(11, 15))
    a_unpaired_outer = set(range(2, 16)) - set(range(3, 9))
    b_unpaired_outer = set(range(2, 16)) - set(range(10, 16))
    assert not a_hairpin & b_hairpin
    assert a_unpaired_outer & b_hairpin and a_unpaired_outer & b_unpaired_outer


def verify():
    check_relaxation_example()
    rng = Random(1985)
    cases = 0
    anchored_comparisons = 0
    lengths = [(0, 0), (0, 5), (1, 5), (4, 5), (5, 6), (6, 6), (6, 7), (7, 7), (3, 4, 4), (5, 6, 6), (6, 6, 6)]
    for sizes in lengths:
        for index in range(4):
            rows = ["".join(rng.choices("ACGU", k=n)) for n in sizes]
            energies = [Energies(n, rng) for n in sizes]
            if index % 2:
                for costs in energies:
                    for table in (costs.hairpin, costs.unary, costs.initiation, costs.pair, costs.gap):
                        for key in table:
                            if rng.random() < 0.14:
                                table[key] = inf
            exact, comparisons = brute(rows, energies)
            result = solve(rows, energies)
            assert result == exact, (sizes, index, exact, result)
            cases += 1
            anchored_comparisons += comparisons

    # A finite optimum that uses a multiloop below a hidden unary chain in one row.
    sizes = (9, 7)
    rows = ["A" * n for n in sizes]
    energies = [Energies(n, rng) for n in sizes]
    for costs in energies:
        costs.hairpin = dict.fromkeys(costs.hairpin, inf)
        costs.unary = dict.fromkeys(costs.unary, inf)
        costs.initiation = dict.fromkeys(costs.initiation, inf)
        costs.pair = dict.fromkeys(costs.pair, 0)
        costs.gap = dict.fromkeys(costs.gap, 0)
        costs.empty = 0
    energies[0].unary[(1, 9), (2, 8)] = 0
    energies[0].initiation[2, 8] = energies[1].initiation[1, 7] = -100
    for costs, child_arcs in zip(energies, (((3, 4), (5, 6)), ((2, 3), (4, 5)))):
        for arc in child_arcs:
            costs.hairpin[arc] = 0
    exact, comparisons = brute(rows, energies)
    assert solve(rows, energies) == exact and exact == -196
    cases += 1
    anchored_comparisons += comparisons
    return {"cases": cases, "distinct_anchored_options": anchored_comparisons, "hidden_branch_optimum": exact}


if __name__ == "__main__":
    import json

    print(json.dumps(verify(), indent=2))
