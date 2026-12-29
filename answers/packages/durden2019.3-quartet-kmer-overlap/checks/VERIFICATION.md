# Independent calculations

Use the commands in [Verification](../VERIFICATION.md). The tests use exact arithmetic and take their path order from the [manuscript](../docs/paper.tex).

## Rational example

[verify.py](verify.py) differentiates the two-mer signal maps at the star with pendant fidelities i/5 and s = 1. It compares the resulting matrices to the entries in [Defs](../lean/QuartetKmer/Defs.lean), multiplies by the proposed inverses on both sides, computes the signed determinants and evaluates the inward directions. It scans the proof sources for placeholders.

## Symbolic derivatives and contrasts

[verify_all_k.py](verify_all_k.py) checks the derivative of the population ratio at zero with symbolic k and positive population. It tests the normalized derivative rows, the contrast equations and the inverse velocity identities. Direct binomial differentiation at sample word lengths and exact rational evaluations test the small-fidelity ordering. The general result uses the derivative argument in [AllKExpansion](../lean/QuartetKmer/AllKExpansion.lean) and [SmallFidelity](../lean/QuartetKmer/SmallFidelity.lean). The script compares statement headers and target names as a separate consistency check.

## Competing fits by rational intervals

[check_fits.py](check_fits.py) generates exact expected distances on 12|34 at a population just below a cut. For a trial population above the cut it recovers each candidate path product x by bisection on (0,1) after clearing denominators. The distance decreases strictly with x and increases strictly with population. Hence each recovered x is continuous and increasing on the bracket whenever both endpoints admit roots.

Opposite signs of x₁₂x₃₄ − x₁₃x₂₄ at the ends of a bracket force equality inside it. At equality, split 14|23 has squared internal fidelity x₁₂x₃₄/(x₁₄x₂₃). The squared pendant fidelities are x₁₄ times the ratios x₁₂/x₂₄ and x₂₄/x₁₂, and x₂₃ times x₁₂/x₁₃ and x₁₃/x₁₂. Their positive square roots reproduce the path products. Interval bounds over the bracket keep every fidelity in (0,1), the pendant fidelities below 1/4 and the internal fidelity above 3/4. The printed intervals use s = 8θ/3. These examples test the existence of actual competitors independently of the local inverse proof.
