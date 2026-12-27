"""Exhaustive small cases and reconstruction checks with a direct completion oracle."""
from itertools import combinations, product
from random import Random

from solve import event_tree, solve, solve_event_forests, solve_one_zero, solve_sparse_exceptions


def oracle(row_count, columns):
    def choices(positive, eligible):
        if not positive:
            return [(0, 0)]
        zeros = [row for row in range(row_count) if eligible & (1 << row)]
        options = []
        for assignment in product((0, 1), repeat=len(zeros)):
            loss = sum(value << row for value, row in zip(assignment, zeros))
            options.append((positive | loss, loss))
        return options

    for assignment in product(*(choices(*column) for column in columns)):
        compatible = True
        for first, second in combinations([x for column in assignment for x in column], 2):
            patterns = {(first >> row & 1, second >> row & 1) for row in range(row_count)}
            if {(1, 0), (0, 1), (1, 1)} <= patterns:
                compatible = False
                break
        if compatible:
            return True
    return False


def check_witness(row_count, columns, extents):
    nodes = event_tree(row_count, extents)
    states = [(0,) * len(columns)]
    seen_rows = set()
    seen_events = set()
    def observed(row, state):
        assert row not in seen_rows
        seen_rows.add(row)
        for c, (positive, eligible) in enumerate(columns):
            if positive >> row & 1:
                assert state[c] == 1
            elif eligible >> row & 1:
                assert state[c] in (0, 2)
            else:
                assert state[c] == 0
    for row in nodes[0][2]:
        observed(row, states[0])
    for parent, events, rows in nodes[1:]:
        current = list(states[parent])
        assert events
        for c, signed_event in events:
            assert (c, signed_event) not in seen_events
            seen_events.add((c, signed_event))
            assert current[c] == 1 - signed_event
            current[c] += 1
        states.append(tuple(current))
        for row in rows:
            observed(row, states[-1])
    assert seen_rows == set(range(row_count))


def all_columns(n):
    for assignment in product((0, 1, 2), repeat=n):
        yield tuple(sum((state == phase) << row for row, state in enumerate(assignment))
                    for phase in (1, 2))


def compare(row_count, columns, solvers):
    expected = oracle(row_count, columns)
    for solver in solvers:
        extents = solver(row_count, columns)
        assert (extents is not None) == expected, (solver.__name__, row_count, columns)
        if extents is not None:
            check_witness(row_count, columns, extents)


def main():
    forest_cases = 0
    for n in range(4):
        for m in range(3):
            for matrix in product(list(all_columns(n)), repeat=m):
                compare(n, matrix, [solve_event_forests, solve_sparse_exceptions, solve])
                forest_cases += 1
    sparse_cases = 0
    for n in range(4):
        choices = [column for column in all_columns(n) if column[1].bit_count() <= 1]
        for matrix in product(choices, repeat=3):
            compare(n, matrix, [solve_one_zero, solve_sparse_exceptions, solve])
            sparse_cases += 1
    source = Random(810239)
    for _ in range(120):
        m = source.randint(3, 6)
        n = source.randint(3, 8)
        fixed = [c for c in all_columns(n) if not c[1]]
        any_column = list(all_columns(n))
        sparse = [c for c in any_column if c[1].bit_count() <= 1]
        matrix = [source.choice(any_column) for _ in range(2)]
        matrix.extend(source.choice(fixed) for _ in range(m - 2))
        compare(n, tuple(matrix), [solve_event_forests, solve_sparse_exceptions, solve])
        matrix = tuple(source.choice(sparse) for _ in range(m))
        compare(n, matrix, [solve_one_zero, solve_sparse_exceptions, solve])
    for m in range(3, 18):
        within = (1 << m) - 1
        matrix = tuple((within ^ (1 << c), 1 << c) for c in range(m))
        assert all(not (p == q or p & q in (0, p, q)) for (p, _), (q, _) in combinations(matrix, 2))
        witness = solve_one_zero(m + 1, matrix)
        assert witness is not None
        check_witness(m + 1, matrix, witness)
    print(f"{forest_cases} exhaustive forest/completion comparisons")
    print(f"{sparse_cases} exhaustive 2-SAT/completion comparisons")
    print("240 seeded mixed or sparse cases and 15 complete-conflict cases")


if __name__ == "__main__":
    main()
