#!/usr/bin/env python3
"""Exact comparisons against direct enumeration and rational elimination."""
from fractions import Fraction as F
import json
from pathlib import Path
import random

from itertools import product
from math import prod
from orbits import entry, score, table, aggregate, touchard_values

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
    assert determinant == eliminate(raw) == F(3**36, 2**78 * 5**151)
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
        "determinant_factorization": "3^36 / (2^78 * 5^151)",
    }


def eliminate(raw):
    a = [row[:] for row in raw]
    result = F(1)
    for i in range(len(a)):
        pivot = next(j for j in range(i, len(a)) if a[j][i])
        if pivot != i:
            a[pivot], a[i] = a[i], a[pivot]
            result = -result
        result *= a[i][i]
        for j in range(i + 1, len(a)):
            if a[j][i]:
                scale = a[j][i] / a[i][i]
                a[j] = [x - scale*y for x, y in zip(a[j], a[i])]
    return result


def matrix(pi, words):
    """Direct projector, updating a full matrix once for each new direction."""
    r = [[F(x == y) for y in words] for x in words]
    q = [[cluster(pi, p, x) for x in words] for p in partitions(len(words[0]))]
    for col in q:
        z = [sum(a*b for a, b in zip(col, row)) for row in r]
        norm = sum(t*t for t in z)
        if norm:
            for i, a in enumerate(z):
                for j, b in enumerate(z):
                    r[i][j] -= a*b/norm
    return r, q


def verify_orbits(pi, n):
    k = len(pi)
    words = list(product(range(k), repeat=n))
    r, q = matrix(pi, words)
    for x, row in zip(words, r):
        assert row == [entry(pi, x, y) for y in words]
        assert all(sum(a*b for a, b in zip(row, col)) == 0 for col in q)
        assert sum(t*t for t in row) == row[words.index(x)] <= 1
    m = [[touchard_values(n, s*t) for t in pi] for s in pi]
    base = words[len(words)//3]
    orbits = {}
    for i, y in enumerate(words):
        orbits.setdefault(table(base, y, k), []).append(i)
    for v, atoms in orbits.items():
        for t, indices in orbits.items():
            direct = sum(col[atoms[0]] * sum(col[j] for j in indices) for col in q)
            assert direct == aggregate(v, t, m)
    weights = list(range(len(words)))
    residual = [sum(a*b for a, b in zip(row, weights)) for row in r]
    assert sum(a*b for a, b in zip(residual, weights)) == sum(t*t for t in residual)
    assert score(pi, [words[0], words[-1], words[0]]) == (2*r[0][-1] + r[0][0])/3


def verify_grid():
    """Direct enumeration of cuts on the partition trees with interior parameters."""
    pi = (F(1, 3), F(2, 3))
    for p in partitions(3):
        blocks = [{i for i, a in enumerate(p) if a == b} for b in sorted(set(p))]
        edges = [{i} for i in range(len(p))] + blocks
        e = len(edges)
        masks = list(product((0, 1), repeat=e))
        law = {}
        for g in masks:
            parts = [tuple(b and i in s for s, b in zip(edges, g)) for i in range(len(p))]
            part = [parts.index(a) for a in parts]
            # Number the blocks consecutively.
            labels = sorted(set(part))
            part = [labels.index(a) for a in part]
            law[g] = [cluster(pi, part, x) for x in product(range(2), repeat=len(p))]
        total = [F(0)] * (2**len(p))
        target = [0]*len(p) + [1]*len(blocks)
        for mask in masks:
            coeff = prod(2 if a == b else -1 for a, b in zip(mask, target))
            point = [F(0)] * len(total)
            for g in masks:
                w = F(prod(2 if a == b else 1 for a, b in zip(mask, g)), 3**e)
                point = [x + w*y for x, y in zip(point, law[g])]
            assert sum(point) == 1 and min(point) >= 0
            total = [x + coeff*y for x, y in zip(total, point)]
        assert total == [cluster(pi, p, x) for x in product(range(2), repeat=len(p))]


def snapshot(name, obj):
    assert json.loads((HERE / name).read_text()) == json.loads(json.dumps(obj)), name


def main():
    verify_grid()
    for pi, n in [([F(1,2)]*2, 4), ([F(1,3), F(2,3)], 5), ([F(1), F(0)], 4),
                  ([F(1,4), F(1,4), F(1,2)], 3), ([F(1)], 2)]:
        verify_orbits(pi, n)
    sample = json.loads((HERE / "entry.json").read_text())
    assert entry(sample["pi"], sample["x"], sample["y"]) == F(3, 112)
    sample = json.loads((HERE / "sites.json").read_text())
    assert score(sample["pi"], sample["sites"]) == F(-11, 672)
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
    snapshot("rank52_certificate.json", certificate)
    chart = Chart(cases[2])
    weights = {p: F(i + 1, sum(range(1, len(chart.parts) + 1)))
               for i, p in enumerate(chart.parts)}
    values = chart.assemble(weights)
    snapshot("demo.json", {"pi": list(map(str, chart.pi)),
             "values": [str(values[chi]) for chi in chart.characters]})
    snapshot("demo_certificate.json", chart.certificate(values))
    answer = {"status": "passed", "arithmetic": "exact fractions and Gaussian elimination",
              "cases": summaries, "left_inverse_identities": total,
              "rank52_minor_entries": 52**2,
              "rank52_minor_determinant": certificate["determinant"],
              "normalization_checks": sum(x["partition_columns"] for x in summaries)}
    snapshot("results.json", answer)
    print("PASS interpolation, orbit sums, projections, score and extra-leaf reconstruction")


if __name__ == "__main__":
    main()
