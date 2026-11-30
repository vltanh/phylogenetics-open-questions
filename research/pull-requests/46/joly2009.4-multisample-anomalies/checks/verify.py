#!/usr/bin/env python3
"""Independent exact checks; this does not compile Lean."""
from fractions import Fraction as F
from pathlib import Path
import json
from anomaly import (coefficient_layers, evaluate_layer, core_scores, harmonic,
                     scores, two_copy_scores, threshold_interval)
from forest_oracle import direct_scores


def main():
    coefficient_cases = 0
    for n, layer in coefficient_layers(30):
        total = {}
        for row in layer.values():
            for j, c in row.items():
                total[j] = total.get(j, F(0)) + c
        assert total[1] == 1 and all(v == 0 for j, v in total.items() if j != 1)
        for x in [F(0), F(1, 10), F(1, 2), F(9, 10), F(1)]:
            law = evaluate_layer(layer, x)
            assert sum(law.values()) == 1 and all(v >= 0 for v in law.values())
            coefficient_cases += 1

    oracle_cases = 0
    topology_entries = 0
    grid = [F(1, 4), F(1, 2), F(9, 10)]
    for m in range(1, 5):
        for a in grid:
            for x in grid:
                expected = scores(m, a, x)
                actual, law = direct_scores(m, a, x)
                assert expected == actual, (m, a, x, expected, actual)
                assert sum(law.values()) == 1 and all(p >= 0 for p in law.values())
                assert expected[0] < expected[2]
                if m == 2:
                    assert expected == two_copy_scores(a, x)
                oracle_cases += 1
                topology_entries += len(law)

    for m in range(2, 51):
        gap = 2 * harmonic(m+2) - 4 + F(2, 3*(m+1))
        assert gap >= F(7, 18)

    threshold_cases = []
    for m in [2, 3, 5, 10]:
        lo, hi = threshold_interval(m, F(1, 2), bits=16)
        slo, rlo, _ = scores(m, F(1, 2), lo)
        shi, rhi, _ = scores(m, F(1, 2), hi)
        assert slo <= rlo and shi >= rhi and hi-lo <= F(1, 2**16)
        threshold_cases.append({'m': m, 'lower': str(lo), 'upper': str(hi)})

    witness = scores(2, F(1, 2), F(9, 10))
    assert witness == (F(3243,4000), F(3019,4000), F(23,24))
    assert witness[0]-witness[1] == F(7,125)
    assert scores(1, F(1, 2), F(9, 10)) == (F(3,5),F(7,10),F(7,10))
    out = {'status': 'exact checks passed; Lean not compiled',
           'count_kernel_cases': coefficient_cases,
           'symbolic_normalizations': 30,
           'literal_gene_law_cases': oracle_cases,
           'literal_gene_topology_entries': topology_entries,
           'arbitrary_count_boundary_checks': 49,
           'witness_costs_AB_BC_AC': list(map(str, witness)),
           'witness_wrong_tree_advantage': '7/125',
           'threshold_brackets': threshold_cases}
    Path(__file__).with_name('results.json').write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps(out, indent=2))


if __name__ == '__main__':
    main()
