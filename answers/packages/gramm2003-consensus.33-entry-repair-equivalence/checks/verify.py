"""Independent exhaustive checks of the transformations, graph, and reference solver."""

from itertools import combinations, product

from reductions import column_graph, reduction, row_graph, single_gap
from repair import (
    assembly_from_graph,
    correction_to_removal,
    cost,
    erase,
    fits,
    fragment_graph,
    removal_to_correction,
    solve,
    two_color,
)


def consistent(matrix, side):
    return all(
        matrix[r][c] is None
        or matrix[s][c] is None
        or matrix[r][c] == matrix[s][c]
        or side[r] != side[s]
        for r in range(len(matrix))
        for s in range(r)
        for c in range(len(matrix[r]))
    )


def feasible(matrix, ploidy=2):
    return any(
        consistent(matrix, s) for s in product(range(ploidy), repeat=len(matrix))
    )


def all_matrices(rows, cols, alphabet):
    for cells in product((None,) + tuple(alphabet), repeat=rows * cols):
        yield [list(cells[r * cols : (r + 1) * cols]) for r in range(rows)]


def all_edits(matrix, alphabet):
    entries = [
        (r, c)
        for r, row in enumerate(matrix)
        for c, x in enumerate(row)
        if x is not None
    ]
    for replacement in product(alphabet, repeat=len(entries)):
        changed = [row[:] for row in matrix]
        for (r, c), value in zip(entries, replacement):
            changed[r][c] = value
        yield changed


def induced(graph, deleted):
    return {
        v: neighbors - deleted for v, neighbors in graph.items() if v not in deleted
    }


def oct_possible(graph, k):
    assert all(
        v not in row and all(v in graph[u] for u in row) for v, row in graph.items()
    )
    for d in range(k + 1):
        for victims in combinations(graph, d):
            if two_color(induced(graph, set(victims))) is not None:
                return True
    return False


def row_column_minimum(matrix, mode):
    graph = row_graph(matrix) if mode == "row" else column_graph(matrix)
    n = len(matrix) if mode == "row" else len(matrix[0]) if matrix else 0
    optimum = n
    for bits in product((False, True), repeat=n):
        victims = {i for i, b in enumerate(bits) if b}
        if mode == "row":
            reduced = [row for r, row in enumerate(matrix) if r not in victims]
        else:
            reduced = [
                [x for c, x in enumerate(row) if c not in victims] for row in matrix
            ]
        possible = feasible(reduced)
        assert (two_color(induced(graph, victims)) is not None) == possible
        if possible:
            optimum = min(optimum, len(victims))
    return optimum


def reduction_checks(matrix):
    for mode in ["row", "column", "entry"]:
        optimum = (
            solve(matrix)["cost"]
            if mode == "entry"
            else row_column_minimum(matrix, mode)
        )
        for k in [0, 1]:
            assert oct_possible(reduction(matrix, mode, k), k) == (optimum <= k)
    for row in matrix:
        idx = [i for i, x in enumerate(row) if x is not None]
        if idx and idx[-1] - idx[0] + 1 != len(idx):
            return
    padded = single_gap(matrix)
    for row in padded:
        idx = [i for i, x in enumerate(row) if x is not None]
        assert [i for i in range(idx[0], idx[-1]) if row[i] is None] == [idx[0] + 1]
    assert solve(padded)["cost"] == solve(matrix)["cost"]


def edge_checks():
    for matrix in [
        [[0, 0, 0], [0, 1, 1], [1, 0, 1], [1, 1, 0]],
        [[0, 1, 0], [1, 1, 0], [1, 1, 1]],
        [[0, 0, 1], [0, 0, 0], [0, 1, 1]],
        [[None, 0, 1], [None, 1, 1], [1, 0, None], [0, None, None]],
    ]:
        reduction_checks(matrix)
        for mode in ["row", "column", "entry"]:
            optimum = (
                solve(matrix)["cost"]
                if mode == "entry"
                else row_column_minimum(matrix, mode)
            )
            assert oct_possible(reduction(matrix, mode, 2), 2) == (optimum <= 2)
    for row in [[1, None, 0], [None, 0, None, None, 1, None]]:
        try:
            single_gap([row])
        except ValueError:
            continue
        raise AssertionError(row)
    for matrix in [[[0, 0], [0, 1], [1, 1], [2, 1]], [[1, 1], [2, 2], [0, 1], [1, 2]]]:
        weights = [[1, 9], [3, 7], [5, 2], [4, 8]]
        positions = [(r, c) for r in range(4) for c in range(2)]
        exact = 100
        for bits in product((False, True), repeat=len(positions)):
            changed = [row[:] for row in matrix]
            for (r, c), b in zip(positions, bits):
                if b:
                    changed[r][c] = None
            if feasible(changed, 3):
                exact = min(exact, cost(matrix, changed, weights))
        assert exact == solve(matrix, weights, 3, (0, 1, 2))["cost"] and exact > 0
    for action in [
        lambda: removal_to_correction([[1]], [[True]], [0], [[None]]),
        lambda: removal_to_correction([[1]], [[1]], [0], [[1]]),
        lambda: correction_to_removal([[1]], [[1]], [-1], [[1]]),
        lambda: correction_to_removal([[1]], [[1, 1]], [0], [[1]]),
        lambda: correction_to_removal([[1]], [[None]], [0], [[1]]),
    ]:
        try:
            action()
        except ValueError:
            continue
        raise AssertionError("Malformed witness accepted")


def main():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    edge_checks()
    matrices = transformations = graph_cases = polyploid = 0
    for rows, cols in [(0, 0), (1, 3), (2, 2), (3, 2), (2, 3)]:
        for matrix in all_matrices(rows, cols, (0, 1)):
            matrices += 1
            reduction_checks(matrix)
            weights = [[(2 * r + c) % 4 for c in range(cols)] for r in range(rows)]
            observed = [
                (r, c)
                for r in range(rows)
                for c in range(cols)
                if matrix[r][c] is not None
            ]
            removal_opt = sum(map(sum, weights))
            full_graph = fragment_graph(matrix)
            for bits in product((False, True), repeat=len(observed)):
                mask = [[False] * cols for _ in range(rows)]
                deleted = set()
                for (r, c), bit in zip(observed, bits):
                    mask[r][c] = bit
                    if bit:
                        deleted.add(("cell", r, c))
                changed = erase(matrix, mask)
                induced = {
                    u: vs - deleted for u, vs in full_graph.items() if u not in deleted
                }
                assert induced == fragment_graph(changed)
                assembly = assembly_from_graph(changed)
                assert (assembly is not None) == feasible(changed)
                graph_cases += 1
                if assembly is not None:
                    side, hap = assembly
                    corrected = removal_to_correction(matrix, mask, side, hap)
                    assert fits(corrected, side, hap)
                    assert cost(matrix, corrected, weights) <= cost(
                        matrix, changed, weights
                    )
                    removal_opt = min(removal_opt, cost(matrix, changed, weights))
                    transformations += 1
            correction_opt = sum(map(sum, weights))
            for corrected in all_edits(matrix, (0, 1)):
                assembly = assembly_from_graph(corrected)
                if assembly is None:
                    continue
                side, hap = assembly
                mask, erased = correction_to_removal(matrix, corrected, side, hap)
                assert fits(erased, side, hap)
                assert cost(matrix, erased, weights) == cost(matrix, corrected, weights)
                correction_opt = min(correction_opt, cost(matrix, corrected, weights))
                transformations += 1
            assert removal_opt == correction_opt == solve(matrix, weights)["cost"]
    for matrix in all_matrices(2, 2, (0, 1, 2)):
        weights = [[0, 2], [3, 1]]
        exact = min(
            cost(matrix, changed, weights)
            for changed in all_edits(matrix, (0, 1, 2))
            if feasible(changed, 3)
        )
        assert solve(matrix, weights, 3, (0, 1, 2))["cost"] == exact
        polyploid += 1
    invalid = 0
    for data in [
        {"matrix": [[0]], "weights": [[-1]]},
        {"matrix": [[0]], "ploidy": 0},
        {"matrix": [[0]], "ploidy": True},
        {"matrix": [[0]], "alphabet": (0, 0)},
        {"matrix": [[2]], "alphabet": (0, 1)},
    ]:
        try:
            solve(**data)
            raise AssertionError("Invalid input was accepted")
        except ValueError:
            invalid += 1
    assert matrices and graph_cases and transformations and polyploid and invalid
    print(
        "PASS exhaustive erasures, corrections, graph masks, copy deletion, gap padding and weighted optima"
    )


if __name__ == "__main__":
    main()
