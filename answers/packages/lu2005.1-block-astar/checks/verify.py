"""Finite cross-checks using literal alignments with no search-state model."""

from fractions import Fraction
from itertools import combinations, product
from random import Random

from astar import Costs, Problem, solve, suffix_bound


def alignments(rows, pos):
    if pos == tuple(map(len, rows)):
        yield ()
        return
    available = [i for i, (row, at) in enumerate(zip(rows, pos)) if at < len(row)]
    for size in range(1, len(available) + 1):
        for selected in combinations(available, size):
            column = tuple(row[at] if i in selected else "-"
                           for i, (row, at) in enumerate(zip(rows, pos)))
            later = tuple(at + (i in selected) for i, at in enumerate(pos))
            for suffix in alignments(rows, later):
                yield (column,) + suffix


def valid(columns, bands, error):
    end = 0
    for band in bands:
        for start in range(end, len(columns)-len(band)+1):
            segment = columns[start:start+len(band)]
            if all("-" not in row and sum(a != b for a, b in zip(row, band))
                   <= len(band) * error for row in zip(*segment)):
                end = start + len(band)
                break
        else:
            return False
    return True


def score(columns, k, costs):
    total = 0
    for i, j in combinations(range(k), 2):
        previous = None
        for col in columns:
            left, right = col[i], col[j]
            if left == right == "-":
                continue
            direction = None
            if "-" in (left, right):
                direction = left == "-"
                total += costs.extension + costs.opening * (direction != previous)
            else:
                default = costs.match if left == right else costs.mismatch
                total += costs.substitutions.get((left, right), default)
            previous = direction
    return total


def exhaustive(problem, error):
    checked = 0
    optimum = None
    for cols in alignments(problem.rows, (0,) * problem.k):
        checked += 1
        if valid(cols, problem.bands, error):
            value = score(cols, problem.k, problem.costs)
            optimum = value if optimum is None else min(optimum, value)
    result = solve(problem)
    assert (result.cost if result else None) == optimum
    if result:
        assert valid(result.alignment, problem.bands, error)
        assert score(result.alignment, problem.k, problem.costs) == optimum
        for i, row in enumerate(problem.rows):
            assert "".join(c[i] for c in result.alignment if c[i] != "-") == row
    return checked


def audit_edges(problem):
    if problem.lower is None:
        return 0
    h, free = suffix_bound(problem), suffix_bound(problem, constrained=False)
    reached = {(0, problem.zero, problem.zero)}
    unseen = list(reached)
    checked = 0
    while unseen:
        state = unseen.pop()
        phase, pos, shape = state
        assert all(a <= x <= b for a, x, b in zip(problem.lower[phase], pos, problem.upper[phase]))
        assert free(state) <= h(state)
        if phase == len(problem.bands) and pos == problem.end:
            assert h(state) == 0
        for next_state, weight in problem.edges(state):
            assert h(state) <= weight + h(next_state)
            checked += 1
            if next_state not in reached:
                unseen.append(next_state)
                reached.add(next_state)
    return checked


def width_witness(k):
    rows = tuple("A" * i + "B" + "A" * (k-1-i) for i in range(k))
    problem = Problem(rows, ("A",) * (k-1))
    widths = [sum(b-a for a, b in zip(lo, hi))
              for lo, hi in zip(problem.lower, problem.upper)]
    assert widths == [1] * k
    assert solve(problem).cost == score(
        tuple(col for i in range(k) for col in
              ([tuple("B" if j == i else "-" for j in range(k))] +
               ([("A",) * k] if i < k-1 else []))),
        k, problem.costs,
    )


def main():
    words = ("", "A", "B", "AB", "BA", "AA")
    cases = [(rows, bands, error, Costs())
             for rows in product(words, repeat=2)
             for bands, error in (((), 0), (("A",), 0), (("AB",), Fraction(1, 2)),
                                  (("A", "B"), 0))]
    rng = Random(4981)
    for _ in range(95):
        rows = tuple("".join(rng.choices("AB", k=rng.randrange(1, 4))) for _ in range(3))
        bands, error = rng.choice((((), 0), (("A",), 0), (("AB",), Fraction(1, 2)),
                                  (("A", "B"), 0)))
        cases.append((rows, bands, error, Costs(
            match=rng.randint(-3, 0), mismatch=rng.randint(0, 4),
            opening=rng.randint(1, 4), extension=rng.randint(1, 3))))
    totals = [0, 0]
    for rows, bands, error, costs in cases:
        problem = Problem(rows, bands, error, costs)
        totals[0] += exhaustive(problem, error)
        totals[1] += audit_edges(problem)
    for k in (2, 5, 12):
        width_witness(k)

    example = Problem(("BABBBA", "ABBBBA", "AAABBB"), ("AB", "A"), Fraction(1, 2))
    constrained = solve(example)
    ordinary = solve(example, suffix_bound(example, constrained=False))
    assert constrained.cost == ordinary.cost == 12
    assert (constrained.expanded, ordinary.expanded) == (14, 46)
    print(f"Checked {len(cases)} instances against {totals[0]} literal alignments and "
          f"{totals[1]} heuristic edge inequalities.")
    print("The constrained bound uses 14 expansions versus 46 on the fixed example.")
    print("The separated-band family has corridor width one with 2, 5 and 12 rows.")


if __name__ == "__main__":
    main()
