# Review record

## Mathematical review

The writing agent, the primary agent, and the agents assigned to discrete geodesics and the symmetrized geodesic algorithm independently checked the argument.

- The two observations are resolved positive-edge trees for `0 < b < a < 1`, not arbitrary SPD matrices.
- Their common Hadamard basis has eigenvalue lists `(U,V,h,h)` and `(U,h,V,h)`, giving barycenter log-spectrum `(u,v,v,w)`.
- The sample stabilizer fixes exactly patterns `(x,x,z)`; the four-point relation forces `z ≥ x`.
- When `z > x`, a valid relabelling improves the score by the strict positive rearrangement gap.
- A minimizing star at `t > 0` would have zero star derivative and negative resolving derivative. At `t = 0`, the star derivative is already negative.
- The proof concerns global minimizers even when a local optimizer might return a star or another stationary candidate.
- The generic theorem does not assume existence; it proves that every existing minimum has a partner. The separate closed-proper argument supplies existence in the actual Wald application.
- The all-taxon extension uses contraction under a single Gaussian marginal and exact independent-block padding. It does not assume that simultaneous block pinching is contractive.
- No intrinsic mean or intrinsic geodesic nonuniqueness is inferred.

The geodesic-algorithm reviewer found the finite mathematical proof sound and the interface free of hidden minimum/nonuniqueness premises. The discrete-geodesics reviewer independently agreed with the fixed locus, strict rearrangement, derivative obstruction, positive-edge midpoint and marginal extension, and checked the calculus APIs against pinned Mathlib sources.

## Source scope

All numbered paper results retain exactly their Lean statement hypotheses. `CompatibleScore` supplies only the ordinary permutation invariance and explicit commuting spectral formula. The full SPD manifold, matrix-log calculus, properness and general tree-metric representation are not introduced as new axioms and are not falsely claimed as formalized here. Their role in the concrete mathematical interpretation is stated in the paper and metadata.

Thirty-two Challenge/Solution signatures were compared against the ordinary library, and the shared definitions are identical. The ordinary source and Solution have no admissions or new axioms. Pinned Mathlib source was inspected for logarithmic derivatives, local-extremum derivatives and tangent-cone APIs. **No Lean compilation, kernel audit, Comparator or NanoDa execution has occurred.** A successful text audit is not kernel verification.

## Independent computation

`verify.py` checks eight symbolic identities, including exact matrix diagonalization, equal pendant realization, strict rearrangement and derivative relations. It then checks twenty parameter pairs. Every minimizing-star illustration has a strictly negative resolving derivative. These calculations support the written proof; they are not a global numerical certification.

`source_audit.py` passes the 32 exact signatures, definitions, admission scan and Mathlib revision. Metadata passes the official v0.4 schema. PDF rendering and final archive integrity are handled by the primary agent before publication.

## Final integration review

The primary agent independently checked the mathematical scope and paper-to-source
correspondence, reran the computational and static source checks, and validated the
metadata against the official v0.4 schema. All **32** independent target
signatures agree with their ordinary library and Solution declarations. The final
**6-page PDF** was rendered and every page visually inspected; the final TeX
pass reported no undefined references or overfull boxes. The submission archive
is built after these checks and verified against the final files.

This is source and mathematical review only: Lean elaboration, kernel checking,
executable axiom extraction, Comparator and NanoDa were not run.

The final two strengthened targets explicitly retain the three possible taxon
relabelings. Their direct case proofs and the updated 32-target signature map were
reviewed by the primary agent after the independent 30-target source review.
