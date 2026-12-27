"""Exact rational path, corridor and affine projection checks on synthetic words."""

from fractions import Fraction as Q
from itertools import combinations, groupby, product

from astar import Costs, Problem, solve, suffix_bound


def literal_alignments(rows):
    """Enumerate each possible assignment of residue letters to occupied columns."""
    for width in range(max(map(len, rows)), sum(map(len, rows)) + 1):
        columns = set(range(width))
        indices = [tuple(combinations(range(width), len(row))) for row in rows[:-1]]
        for chosen in product(*indices):
            occupied = set().union(*map(set, chosen))
            required = columns - occupied
            residual = len(rows[-1]) - len(required)
            if residual < 0:
                continue
            for extra in combinations(sorted(occupied), residual):
                last = sorted(required.union(extra))
                characters = [dict(zip(slots, row)) for slots, row in zip((*chosen, last), rows)]
                yield tuple(tuple(row.get(index, "-") for row in characters) for index in range(width))


def band_occurrences(columns, band, error):
    for start in range(len(columns) - len(band) + 1):
        segment = columns[start:start + len(band)]
        if all("-" not in row and sum(a != b for a, b in zip(row, band)) <= error * len(band)
               for row in zip(*segment)):
            yield start


def has_witness(columns, bands, error):
    choices = [tuple(band_occurrences(columns, band, error)) for band in bands]
    return any(all(a + len(band) <= b for a, b, band in zip(starts, starts[1:], bands))
               for starts in product(*choices))


def pair_score(columns, costs):
    events = [(x, y) for x, y in columns if x != "-" or y != "-"]
    score = Q(0)
    for mode, group in groupby(events, key=lambda pair: (pair[0] == "-", pair[1] == "-")):
        if True in mode:
            score += costs.opening + costs.extension * sum(1 for _ in group)
        else:
            score += sum(costs.substitutions.get((x, y), costs.match if x == y else costs.mismatch)
                         for x, y in group)
    return score


def whole_score(columns, pairs, costs):
    return sum(pair_score(((col[i], col[j]) for col in columns), costs) for i, j in pairs)


def exact_suffix(prefix, rows, bands, error, costs):
    prefix_cost = pair_score(prefix, costs)
    scores = [
        pair_score((*prefix, *suffix), costs) - prefix_cost
        for suffix in literal_alignments(rows) if has_witness(suffix, bands, error)
    ]
    return min(scores)


def verify(problem, error):
    constrained = suffix_bound(problem)
    unrestricted = suffix_bound(problem, constrained=False)
    start = (0, problem.zero, problem.zero)
    histories = {start: ()}
    pending = [start]
    while pending:
        state = pending.pop()
        phase, offsets, shape = state
        columns = histories[state]
        expected = [Q(0), Q(0)]
        for i, j in problem.pairs:
            prefix = tuple((c[i], c[j]) for c in columns)
            projected = [(x, y) for x, y in prefix if x != "-" or y != "-"]
            left_open = bool(projected and projected[-1][1] == "-")
            right_open = bool(projected and projected[-1][0] == "-")
            assert (shape[i] > shape[j], shape[i] < shape[j]) == (left_open, right_open)
            rows = (problem.rows[i][offsets[i]:], problem.rows[j][offsets[j]:])
            expected[0] += exact_suffix(prefix, rows, problem.bands[phase:], error, problem.costs)
            expected[1] += exact_suffix(prefix, rows, (), error, problem.costs)
        assert constrained(state) == expected[0]
        assert unrestricted(state) == expected[1] <= expected[0]
        old = whole_score(columns, problem.pairs, problem.costs)
        for target, delta in problem.edges(state):
            extension = tuple(problem.columns(state, target))
            later = columns + extension
            assert delta == whole_score(later, problem.pairs, problem.costs) - old
            if target not in histories:
                histories[target] = later
                pending.append(target)

    answer = solve(problem)
    expected = min(whole_score(columns, problem.pairs, problem.costs)
                   for columns in literal_alignments(problem.rows)
                   if has_witness(columns, problem.bands, error))
    assert answer.cost == expected
    assert has_witness(answer.alignment, problem.bands, error)
    assert whole_score(answer.alignment, problem.pairs, problem.costs) == expected


def explicit_boundary(costs):
    problem = Problem(("XXABX", "AB", "ZAB"), ("AB",), costs=costs)
    state = (0, problem.zero, problem.zero)
    columns = ()
    for phase, pos in (
        (0, (1, 0, 0)), (0, (1, 0, 1)), (0, (2, 0, 1)),
        (1, (4, 2, 3)), (1, (5, 2, 3)),
    ):
        target, _ = next((target, score) for target, score in problem.edges(state)
                         if target[:2] == (phase, pos))
        columns += tuple(problem.columns(state, target))
        state = target
    projected = [(a, b) for a, b, _ in columns]
    expected = (2 * costs.opening + 3 * costs.extension +
                costs.substitutions["A", "A"] + costs.substitutions["B", "B"])
    assert pair_score(projected, costs) == expected


def main():
    costs = Costs(match=Q(-3, 5), mismatch=Q(1, 6), opening=Q(5, 4),
                  extension=Q(2, 3), substitutions={
                      ("A", "A"): Q(-7, 3), ("B", "B"): Q(-1, 3),
                      ("A", "B"): Q(13, 7), ("B", "A"): Q(-11, 8),
                  })
    explicit_boundary(costs)
    for rows, bands, error in (
        (("AAB", "AB", "ZAB"), ("AB",), Q(0)),
        (("AB", "BA", ""), (), Q(0)),
        (("XABC", "AZBC", "YABC"), ("AB", "C"), Q(1, 2)),
        (("AB", "AB", "AB"), ("A", "B"), Q(0)),
        (("AXAB", "ABAB"), ("AB",), Q(1, 2)),
        (("AB",), ("AB",), Q(0)),
    ):
        verify(Problem(rows, bands, error, costs), error)
    assert solve(Problem(("A", "AA"), ("A", "A"), costs=costs)) is None
    for rows, bands in ((("-A", "A"), ()), (("A", "A"), ("-",))):
        try:
            Problem(rows, bands, costs=costs)
        except ValueError:
            pass
        else:
            raise AssertionError("Input accepted a gap symbol as an ungapped residue")
    print("Literal rational pair optima and affine boundary checks passed")


if __name__ == "__main__":
    main()
