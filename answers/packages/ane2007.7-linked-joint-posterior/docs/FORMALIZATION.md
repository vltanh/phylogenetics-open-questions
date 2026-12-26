# Lean draft

`LinkedConcordance.Defs` defines sampled chromosome states and partition validity, the clade marks, the mutation tilt, topology-marked Fourier coefficients, posterior weights, and finite-epoch operators. The seven statements in `LinkedConcordance.Solution` cover the root contraction system, path-sign parity, Fourier inversion and Bayes normalization, a single uniformization error bound, and the clock moment integral and strict ordering.

The remaining formalization work is to construct the complete coalescent trajectory law in Lean, prove the finite-state and root transience hypotheses for the model, formalize the Feynman–Kac step from the path law and the resulting composition through population relabellings, and join the declared lemmas to the full likelihood and tree recovery theorems. The Lean files leave seven proof bodies unfinished and contain no named axioms. This declaration inventory is a static check. Lean compilation and Comparator are deferred.

The standalone package pins Lean `v4.37.0-rc1`, mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, and the transitive revisions in `lake-manifest.json`.
