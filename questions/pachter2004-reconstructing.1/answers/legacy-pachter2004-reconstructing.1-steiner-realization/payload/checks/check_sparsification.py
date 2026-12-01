#!/usr/bin/env python3
"""Check literal graphs, exact Steiner minima, path intersections and reductions."""
import json
from fractions import Fraction
from itertools import combinations
from steiner import connects, edge, subsets, sparsify, check_path_certificate, lex_connector, steiner_dp


def main():
    counters = {"graphs": 0, "demand_values": 0, "pieces": 0,
                "suppression_steps": 0, "max_vertex_bound": 0}
    for N in range(3, 6):
        universe = list(combinations(range(N), 2))
        for mask in range(1 << len(universe)):
            es = [e for j, e in enumerate(universe) if mask >> j & 1]
            if len(es) > 6 or not connects(es, range(N)):
                continue
            for mode in range(2):
                graph = {e: Fraction(1 if mode == 0 else 1 + ((e[0] * 7 + e[1] * 3) % 4))
                         for e in es}
                for n in [N - 1, N]:
                    demands = subsets(n, min(3, n))
                    reduced, cert = sparsify(graph, range(n), demands)
                    out = check_path_certificate(graph, range(n), demands, reduced, cert)
                    for s in demands:
                        assert lex_connector(graph, s)[0][0] == steiner_dp(graph, s)
                        counters["demand_values"] += 1
                    counters["graphs"] += 1
                    counters["pieces"] += out["pieces"]
                    counters["suppression_steps"] += len(cert["suppressions"])
                    counters["max_vertex_bound"] = max(counters["max_vertex_bound"], out["vertex_bound"])
    # A subdivided four-terminal graph with nontrivial path overlaps.
    graph = {edge(0, 4): Fraction(1), edge(4, 5): Fraction(2), edge(5, 1): Fraction(1),
             edge(4, 2): Fraction(3), edge(5, 3): Fraction(4), edge(2, 3): Fraction(5)}
    demands = subsets(4, 4)
    reduced, cert = sparsify(graph, range(4), demands)
    check_path_certificate(graph, range(4), demands, reduced, cert)
    counters["all_subset_fixture"] = {"values": len(demands), "output_edges": len(reduced)}
    print(json.dumps(counters, indent=2))


if __name__ == "__main__":
    main()
