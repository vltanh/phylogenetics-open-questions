#!/usr/bin/env python3
"""Exact rational checks of the literal four-state quartet certificate.

This program sums over both unobserved internal states. It does not use a
Fourier parameterization to establish the 256 site-pattern equalities.
It does not invoke Lean or certify Lean elaboration.
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
A = tuple(map(F, ("1/8", "1/8", "1/8", "1/8", "15/16")))
B = tuple(map(F, ("9/16", "1/16", "5/16", "3/16", "11/12")))
W = (F(69, 100), F(31, 100))
D = (F(1107, 208 * 64), F(1591, 3420 * 64),
     F(533, 192 * 64), F(7353, 4625 * 64), F(27417, 35260))
STATES = range(4)
CLASSES = tuple(product(range(2), repeat=3))


def kimura(a: F, b: F, c: F) -> tuple[tuple[F, ...], ...]:
    row = ((1 + a*c + b*c + a*b) / 4,
           (1 - a*c + b*c - a*b) / 4,
           (1 + a*c - b*c - a*b) / 4,
           (1 - a*c - b*c + a*b) / 4)
    return tuple(tuple(row[i ^ j] for j in STATES) for i in STATES)


def jukes_cantor(d: F) -> tuple[tuple[F, ...], ...]:
    return tuple(tuple((1 + 3*d if i == j else 1 - d) / 4
                       for j in STATES) for i in STATES)


def quartet(m, x, split13=False) -> F:
    """Uniform root at the internal vertex incident with leaf 1."""
    a, b, c, d = x
    if split13:
        return sum((F(1, 4) * m[0][h][a] * m[2][h][c] * m[4][h][k]
                    * m[1][k][b] * m[3][k][d]
                    for h, k in product(STATES, repeat=2)), F(0))
    return sum((F(1, 4) * m[0][h][a] * m[1][h][b] * m[4][h][k]
                * m[2][k][c] * m[3][k][d]
                for h, k in product(STATES, repeat=2)), F(0))


def hadamard_coordinate(p, chars) -> F:
    return sum((v * (-1) ** sum((x & g).bit_count()
                                for x, g in zip(pattern, chars))
                for pattern, v in p.items()), F(0))


def main() -> None:
    assert all(0 < x < 1 for x in (*A, *B, *D))
    sources = {bits: tuple(kimura(*((A, B)[bit][e] for bit in bits))
                           for e in range(5)) for bits in CLASSES}
    target = tuple(jukes_cantor(d) for d in D)
    weights = {bits: W[bits[0]] * W[bits[1]] * W[bits[2]] for bits in CLASSES}
    assert sum(weights.values()) == 1 and all(w > 0 for w in weights.values())
    for tree in (*sources.values(), target):
        for m in tree:
            assert all(v > 0 for row in m for v in row)
            assert all(sum(row) == 1 for row in m)
            assert all(m[i][j] == m[j][i] for i, j in product(STATES, repeat=2))
    # Strict generator signs follow from 0<f<1 and -log(f)/2>0.
    # Target rates are -log(D[e])/4>0. These analytic implications are
    # proved in the Lean source and manuscript, not approximated here.
    patterns = tuple(product(STATES, repeat=4))
    component = {bits: {x: quartet(m, x) for x in patterns}
                 for bits, m in sources.items()}
    target_p = {x: quartet(target, x, split13=True) for x in patterns}
    mixed_p = {x: sum(weights[bits] * component[bits][x] for bits in CLASSES)
               for x in patterns}
    for p in (*component.values(), target_p, mixed_p):
        assert sum(p.values()) == 1 and all(v > 0 for v in p.values())
    assert mixed_p == target_p
    assert len({tuple(component[b].values()) for b in CLASSES}) == 8
    # Independent all-character Fourier comparison, derived from the
    # already-computed literal marginal probabilities.
    assert all(hadamard_coordinate(mixed_p, g) == hadamard_coordinate(target_p, g)
               for g in patterns)
    # Target has a nonzero internal edge: no collapse to a star.
    assert 0 < D[4] < 1
    family_checks = 0
    family_coordinates = []
    for scale in (F(1, 3), F(1, 2), F(2, 3)):
        extended_sources = {
            bits: (*tree[:3], kimura(*((A, B)[bit][3] * scale for bit in bits)), tree[4])
            for bits, tree in sources.items()}
        extended_target = (*target[:3], jukes_cantor(D[3] * scale**2), target[4])
        for pattern in patterns:
            left = sum(weights[b] * quartet(extended_sources[b], pattern) for b in CLASSES)
            right = quartet(extended_target, pattern, split13=True)
            assert left == right
            family_checks += 1
        p0000 = quartet(extended_target, (0, 0, 0, 0), split13=True)
        assert p0000 == F(163169393183, 41231686041600) + F(903073583427, 27487790694400000)*scale**2
        family_coordinates.append(p0000)
    assert len(set(family_coordinates)) == 3
    result = {
        "status": "passed", "lean_compiled": False,
        "source_classes": 8, "distinct_source_distributions": 8,
        "exact_literal_pattern_equalities": len(patterns),
        "exact_fourier_equalities": len(patterns),
        "strict_stochastic_symmetric_edge_matrices": 45,
        "strict_normalized_distributions": 10,
        "exact_family_pattern_equalities": family_checks,
        "exact_family_coordinate_checks": 3,
        "weights": {''.join(map(str, b)): str(weights[b]) for b in CLASSES},
        "binary_fidelities": [[str(v) for v in A], [str(v) for v in B]],
        "target_JC_fidelities": [str(v) for v in D],
        "target_internal_fidelity": str(D[4]),
        "generator_positivity": "Analytic source proof; all ten binary fidelities and five target fidelities lie strictly between zero and one.",
    }
    (ROOT / "checks/results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
