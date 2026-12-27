# Lean scope

The model defines fully resolved unrooted trees as compatible split families, parsimony by minimizing the number of state changes, and independent inputs by their exponential prefix mass. `tree_nonempty` constructs the nested split family associated with initial segments of the ordered taxon set. The probability results normalize the source and profile masses and identify the centered second profile moment with the sum of the source variances.

The finite pairwise loss bound follows by comparing its indicator with the squared centered contrast divided by the squared positive mean. The finite union bound controls failure of strict optimality. `moment_condition_sufficient` applies these bounds to the actual MRP prefix model and formalizes the sufficient implication of Theorem 1. The algebraic results prove the split-weight identity in Section 2 and the monotonicity, sign, unique root and rational bracket for the polynomial of Theorem 2.

The manuscript supplies the biological interpretation of split restriction and the rooted outgroup bridge, the necessity implication of Theorem 1 and its Gaussian approximation, and the derivation of the RF phase and schedule classifications from the finite moment tables. The exact Python checks verify those tables. Lean proves polynomial behavior independently of the identification of the weakest RF rival.

From the `lean` directory, build with `lake build` and run `lake env lean scripts/Audit.lean`. The Comparator configuration is [comparator.json](../lean/palomar/MRPPhase/comparator.json). The archive uses the pinned toolchain and Mathlib revisions in [lean-toolchain](../lean/lean-toolchain) and [lake-manifest.json](../lean/lake-manifest.json).
