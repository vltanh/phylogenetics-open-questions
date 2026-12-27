# Lean coverage

The [canonical proofs](../lean/GlobalGlocalOdds/Main.lean) verify the normalized emissions and unit-tilt masses, the finite path-sum and maximum factorizations, the raw length correction, the finite Forward scan bound, and the equality of the finite background probabilities with the null stream's prefix law. They apply Mathlib's central limit theorem to the independent informative coordinates of that stream. The rate comparison proves the Forward equality criterion and the strict Viterbi bound through the finite cumulants and their Legendre transforms.

The fixed-core and Brownian glocal limits, the nonlattice upper-tail ratio, the subexponential glocal probability rates and the exponential-target limits are manuscript results. The exact synthetic checks evaluate the finite score formulas and distributions.

Run `lake build` and `lake env lean scripts/Audit.lean` in the Lean project. The Challenge provides Comparator's statements, and the Solution imports the canonical proofs.
