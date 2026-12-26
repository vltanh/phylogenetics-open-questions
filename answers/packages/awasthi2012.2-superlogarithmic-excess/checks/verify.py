"""Finite exact checks for the radius-two encoding and private coordinates."""

from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "awasthi2012.1-radius-two"))
from check import all_costs


def vertex_cover_size(dimension, edges):
    edge_masks = [(1 << u) | (1 << v) for u, v in edges]
    return min(
        mask.bit_count()
        for mask in range(1 << dimension)
        if all(mask & edge for edge in edge_masks)
    )


def clause_graph(variable_count, clauses):
    edges = [(2 * variable, 2 * variable + 1) for variable in range(variable_count)]
    for clause_index, clause in enumerate(clauses):
        base = 2 * variable_count + 3 * clause_index
        edges.extend(combinations(range(base, base + 3), 2))
        edges.extend((base + index, literal) for index, literal in enumerate(clause))
    return 2 * variable_count + 3 * len(clauses), edges


def satisfies(clauses, assignment):
    return all(any(assignment[literal // 2] == literal % 2 for literal in clause)
               for clause in clauses)


def check_sat_encoding():
    for variables in (1, 2):
        clause_options = list(combinations_with_replacement(range(2 * variables), 3))
        assignments = list(product((0, 1), repeat=variables))
        for length in range(3):
            for clauses in combinations_with_replacement(clause_options, length):
                dimension, edges = clause_graph(variables, clauses)
                optimum = vertex_cover_size(dimension, edges)
                threshold = variables + 2 * len(clauses)
                assert optimum >= threshold
                assert (optimum == threshold) == any(
                    satisfies(clauses, assignment) for assignment in assignments
                )
                assert set().union(*map(set, edges)) == set(range(dimension))

                triangles = list(combinations(range(dimension, dimension + 3), 2))
                augmented = vertex_cover_size(dimension + 3, edges + triangles)
                assert augmented == optimum + 2
                excess = len(edges) + optimum - dimension
                assert excess >= 0
                assert len(edges + triangles) + augmented - (dimension + 3) == excess + 2


def check_cube_padding(costs):
    for old_dimension in range(4):
        old_vertex_count = 1 << old_dimension
        for fresh_count in range(1, 5 - old_dimension):
            fresh_terminals = sum(1 << (1 << i)
                                  for i in range(old_dimension, old_dimension + fresh_count))
            for terminal_mask in range(1, 1 << old_vertex_count, 2):
                padded = terminal_mask | fresh_terminals
                edge_cost = costs[old_dimension][terminal_mask]
                assert costs[old_dimension + fresh_count][padded] == edge_cost + fresh_count
                old_vertices = [v for v in range(old_vertex_count) if terminal_mask & (1 << v)]
                if all(v.bit_count() <= 2 for v in old_vertices):
                    assert all(v.bit_count() <= 2 for v in range(1 << (old_dimension + fresh_count))
                               if padded & (1 << v))


def check_edge_encoding(costs):
    for dimension in range(5):
        possible_edges = list(combinations(range(dimension), 2))
        for length in range(len(possible_edges) + 1):
            for edges in combinations(possible_edges, length):
                terminals = 1 + sum(1 << ((1 << u) | (1 << v)) for u, v in edges)
                assert costs[dimension][terminals] == length + vertex_cover_size(dimension, edges)


if __name__ == "__main__":
    costs = [all_costs(dimension) for dimension in range(5)]
    check_sat_encoding()
    check_edge_encoding(costs)
    check_cube_padding(costs)
    print("SAT cover thresholds, triangle excess, radius-two edge costs and exact cube padding pass.")
