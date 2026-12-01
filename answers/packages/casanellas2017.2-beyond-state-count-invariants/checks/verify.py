#!/usr/bin/env python3
"""Independent exact checks; this does not run or certify the Lean kernel."""
from fractions import Fraction as F
import json
from pathlib import Path
import random

import sympy as sp

from invariants import Chart, cluster, partitions, refines

HERE = Path(__file__).resolve().parent


def verify_chart(pi):
    chart = Chart(pi)
    table = {p: {chi: cluster(chart.pi, p, chi) for chi in chart.characters}
             for p in chart.parts}
    identities = 0
    for p in chart.parts:
        assert sum(table[p].values()) == 1
        recovered = chart.recover(table[p])
        for q in chart.parts:
            assert recovered[q] == int(q == p)
            identities += 1
    rng = random.Random(20261129 + chart.k)
    coefficients = {p: F(rng.randrange(-7, 12), 19) for p in chart.parts}
    values = chart.assemble(coefficients)
    assert chart.recover(values) == coefficients
    assert not any(chart.residuals(values).values())
    for chi in chart.characters:
        form = chart.residual_form(chi)
        assert chart.evaluate(form, values) == 0
        assert all(cluster(chart.pi, p, chi) == 0
                   for p in chart.parts if not refines(p, chi))
    # A coordinate with a nonzero residual equation gives an explicit outside point.
    witness = next((chi, chart.residual_form(chi)) for chi in chart.characters
                   if chart.residual_form(chi))
    coordinate = next(iter(witness[1]))
    outside = dict(values)
    outside[coordinate] += F(1, 37)
    assert chart.evaluate(witness[1], outside) != 0
    assert any(chart.residuals(outside).values())
    return chart, identities


def rank52_certificate():
    chart = Chart([F(1, 10), F(2, 10), F(3, 10), F(4, 10)])
    assert len(chart.parts) == 52
    rows = [chart.second] + chart.parts[1:]
    assert chart.first in rows and len(set(rows)) == 52
    raw = [[cluster(chart.pi, p, chi) for p in chart.parts] for chi in rows]
    transformed = [row[:] for row in raw]
    pair_row = rows.index(chart.first)
    transformed[0] = [a - b for a, b in zip(raw[0], raw[pair_row])]
    diagonal = [transformed[i][i] for i in range(52)]
    assert all(diagonal)
    assert all(transformed[i][j] == 0 for i in range(52) for j in range(i + 1, 52))
    determinant = F(1)
    for value in diagonal:
        determinant *= value
    independent_det = sp.Matrix(raw).det(method="domain-ge")
    assert determinant == F(int(sp.numer(independent_det)), int(sp.denom(independent_det)))
    return {
        "states": 4,
        "leaves": 5,
        "frequencies": list(map(str, chart.pi)),
        "rank": 52,
        "column_partitions": chart.parts,
        "row_patterns": rows,
        "row_operation": f"row 0 := row 0 - row {pair_row}",
        "transformed_matrix": "lower triangular with the following nonzero diagonal",
        "diagonal": list(map(str, diagonal)),
        "determinant": str(determinant),
        "determinant_factorization": str(sp.factorint(sp.numer(independent_det))) + " / " +
                                     str(sp.factorint(sp.denom(independent_det))),
        "verification": "All 2704 entries constructed from the actual partition probability; triangularity and an independent exact determinant computation agree.",
        "lean_status": "This numerical certificate is a reference-code check, not a Lean kernel execution.",
    }


def main():
    cases = [
        [F(1, 3), F(2, 3)],
        [F(1, 6), F(2, 6), F(3, 6)],
        [F(1, 4), F(1, 4), F(1, 2)],
        [F(1, 10), F(2, 10), F(3, 10), F(4, 10)],
        [F(1, 5), F(1, 5), F(1, 5), F(2, 5)],
    ]
    summaries, total = [], 0
    for pi in cases:
        chart, identities = verify_chart(pi)
        total += identities
        summaries.append({"frequencies": list(map(str, pi)), "states": chart.k,
                          "leaves": chart.n, "partition_columns": len(chart.parts),
                          "left_inverse_identities": identities,
                          "residual_coordinate_checks": len(chart.characters)})
    certificate = rank52_certificate()
    (HERE / "rank52_certificate.json").write_text(json.dumps(certificate, indent=2) + "\n")
    chart = Chart(cases[2])
    weights = {p: F(i + 1, sum(range(1, len(chart.parts) + 1)))
               for i, p in enumerate(chart.parts)}
    values = chart.assemble(weights)
    (HERE / "demo.json").write_text(json.dumps({"pi": list(map(str, chart.pi)),
        "values": [str(values[chi]) for chi in chart.characters]}, indent=2) + "\n")
    (HERE / "demo_certificate.json").write_text(json.dumps(chart.certificate(values), indent=2) + "\n")
    answer = {"status": "passed", "arithmetic": "exact fractions and SymPy exact determinant",
              "cases": summaries, "left_inverse_identities": total,
              "rank52_minor_entries": 52**2,
              "rank52_minor_determinant": certificate["determinant"],
              "normalization_checks": sum(x["partition_columns"] for x in summaries),
              "source_check": "separate verify_source.py",
              "lean_compilation": "not run", "palomar_comparison": "not run"}
    (HERE / "results.json").write_text(json.dumps(answer, indent=2) + "\n")
    print(json.dumps(answer, indent=2))


if __name__ == "__main__":
    main()
