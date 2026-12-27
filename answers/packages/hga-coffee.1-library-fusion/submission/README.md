# Standalone Lean source

The archive bundles the [Lean project](../lean), source manuscript and
synthetic checkers. Its first directory contains the project and its
license. Run `lake build` from the archive's `lean` directory, then
run `lake env lean scripts/Audit.lean` for the axiom audit.

The [Comparator configuration](../lean/palomar/FusedCoffee/comparator.json)
specifies the Challenge, Solution, declarations and external kernels.
The [research scope](../lean/palomar/FusedCoffee/formalization.yaml)
identifies the manuscript claims covered by the verification.
