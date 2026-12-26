#!/usr/bin/env python3
"""Independent exhaustive checks of the transformations, graph, and reference solver."""
from itertools import product
from repair import (assembly_from_graph, correction_to_removal, cost, erase, fits,
                    fragment_graph, removal_to_correction, solve, two_color)


def consistent(matrix, side):
    return all(matrix[r][c] is None or matrix[s][c] is None or
               matrix[r][c] == matrix[s][c] or side[r] != side[s]
               for r in range(len(matrix)) for s in range(r)
               for c in range(len(matrix[r])))


def feasible(matrix, ploidy=2):
    return any(consistent(matrix, s) for s in product(range(ploidy), repeat=len(matrix)))


def all_matrices(rows, cols, alphabet):
    for cells in product((None,) + tuple(alphabet), repeat=rows * cols):
        yield [list(cells[r * cols:(r + 1) * cols]) for r in range(rows)]


def all_edits(matrix, alphabet):
    entries = [(r,c) for r,row in enumerate(matrix) for c,x in enumerate(row) if x is not None]
    for replacement in product(alphabet, repeat=len(entries)):
        changed = [row[:] for row in matrix]
        for (r,c), value in zip(entries, replacement):
            changed[r][c] = value
        yield changed


def main():
    matrices = transformations = graph_cases = polyploid = 0
    for rows, cols in [(0,0),(1,3),(2,2),(3,2),(2,3)]:
        for matrix in all_matrices(rows, cols, (0,1)):
            matrices += 1
            weights = [[(2*r+c) % 4 for c in range(cols)] for r in range(rows)]
            observed = [(r,c) for r in range(rows) for c in range(cols) if matrix[r][c] is not None]
            removal_opt = sum(map(sum, weights))
            full_graph = fragment_graph(matrix)
            for bits in product((False, True), repeat=len(observed)):
                mask = [[False]*cols for _ in range(rows)]
                deleted = set()
                for (r,c), bit in zip(observed,bits):
                    mask[r][c] = bit
                    if bit:
                        deleted.add(('cell',r,c))
                changed = erase(matrix, mask)
                induced = {u: vs-deleted for u,vs in full_graph.items() if u not in deleted}
                assert induced == fragment_graph(changed)
                assembly = assembly_from_graph(changed)
                assert (assembly is not None) == feasible(changed)
                graph_cases += 1
                if assembly is not None:
                    side, hap = assembly
                    corrected = removal_to_correction(matrix, mask, side, hap)
                    assert fits(corrected, side, hap)
                    assert cost(matrix, corrected, weights) <= cost(matrix, changed, weights)
                    removal_opt = min(removal_opt, cost(matrix, changed, weights))
                    transformations += 1
            correction_opt = sum(map(sum, weights))
            for corrected in all_edits(matrix, (0,1)):
                assembly = assembly_from_graph(corrected)
                if assembly is None:
                    continue
                side, hap = assembly
                mask, erased = correction_to_removal(matrix, corrected, side, hap)
                assert fits(erased, side, hap)
                assert cost(matrix, erased, weights) == cost(matrix, corrected, weights)
                correction_opt = min(correction_opt, cost(matrix, corrected, weights))
                transformations += 1
            assert removal_opt == correction_opt == solve(matrix, weights)['cost']
    for matrix in all_matrices(2,2,(0,1,2)):
        weights = [[0,2],[3,1]]
        exact = min(cost(matrix, changed, weights) for changed in all_edits(matrix,(0,1,2))
                    if feasible(changed,3))
        assert solve(matrix, weights, 3, (0,1,2))['cost'] == exact
        polyploid += 1
    invalid = 0
    for data in [dict(matrix=[[0]], weights=[[-1]]),
                 dict(matrix=[[0]], ploidy=0),
                 dict(matrix=[[2]], alphabet=(0,1))]:
        try:
            solve(**data)
            raise AssertionError('Invalid input was accepted')
        except ValueError:
            invalid += 1
    print(f'PASS: {matrices} binary matrices, {graph_cases} induced graphs, '
          f'{transformations} witness transformations, {polyploid} ternary triploid matrices; '
          f'{invalid} invalid inputs rejected.')


if __name__ == '__main__':
    main()
