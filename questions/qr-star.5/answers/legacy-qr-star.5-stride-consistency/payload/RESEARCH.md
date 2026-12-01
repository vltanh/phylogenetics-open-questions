# Selection and research record

**Status:** **Partial** for `qr-star.5`. Arbitrary loss rates, DISCO+QR and STRIDE's separate probability assignments remain open here.

## Chosen question

`qr-star.5` asks whether STRIDE or DISCO+QR is statistically consistent under any duplication–loss model. STRIDE dates to 2017; the explicit consistency question is repeated in QR-STAR (2023), §6. This is one question directory. Original QR's MSC consistency question is handled separately, not duplicated here.

The target was chosen because a proof for an existing practical rooting method has greater impact than another abstract root-identification lemma. Existing repository/PR work on USTAR quintet recovery, unrooted reconciliation, and general network root identification was excluded.

## Prior-work audit

Read the STRIDE paper (doi:10.1093/molbev/msx259), its exact detector and objective at upstream commit `4bc570b3a1efffe96215eab185ef89b4271c375c`, the QR-STAR conclusion, and DISCO+QR's description of STRIDE. Primary-source searches on 2026-11-29 for STRIDE + statistical consistency, duplication–loss consistency, and lossless rooting did not locate a published theorem supplying the result proved here. The search is not a guarantee of novelty; specialist review is still needed.

Relevant primary sources:

- https://doi.org/10.1093/molbev/msx259
- https://pmc.ncbi.nlm.nih.gov/articles/PMC5850722/
- https://github.com/davidemms/STRIDE/tree/4bc570b3a1efffe96215eab185ef89b4271c375c
- https://doi.org/10.1089/cmb.2023.0185
- https://link.springer.com/chapter/10.1007/978-3-031-29119-7_3
- https://doi.org/10.1093/bioadv/vbad015

## Established

- A lossless genealogy induction identifies every parent-side component as the complement of the current true clade or the entire species set. This makes the same-minimum-block test sound before applying STRIDE's stronger filters.
- Isolated root-child duplications pass the complete local detector, including the grandchild occupancy check.
- Complete characterization of unique MP rooting for any multiset of true-clade calls: every nonsingleton root-child block must occur, and these one or two blocks suffice.
- Arbitrary corrupt calls can be controlled through a deterministic count budget.
- A full lossless birth genealogy provides the necessary domination for unbounded gene families: count × loss probability is bounded through the second moment, not an unsupported bounded-family assumption.
- An explicit nonempty region of positive, branch-specific loss rates gives positive expected gaps and strong consistency. The statement also allows branch-dependent birth rates and zero birth rates away from the required root-child edges.
- A finite-sample wrong-edge-or-tie bound and an almost-sure eventual unique-MP result follow from actual score differences, allowing dependence among different candidates.

## Stopped extensions and remaining gaps

1. **All loss rates:** the rare-loss perturbation bound becomes negative at larger rates. No claim that this reflects the true boundary of STRIDE is made. Closing this requires a model-specific comparison of systematic false versus true calls.
2. **STRIDE probabilities:** the program's separate Poisson root-probability model and its fitted nuisance parameters are not the same object as the MP-root objective. The source returns an MP-root topology. No posterior calibration or posterior consistency was established.
3. **DISCO+QR:** decomposition changes the distribution and dependence of single-copy trees. This was not mixed into the STRIDE proof; the other half of the catalogue question remains open here.
4. **GDL+ILS or estimation error:** lossless copies no longer necessarily cover the correct local topology. Those models require a new soundness/expected-gap argument.
5. **Formal stochastic construction:** standard Poisson/Yule identities are used explicitly, but the entire continuous-time genealogy law has not been constructed in Lean. Structural and analytic transfer proofs are source-complete drafts; compiling and connecting the process are separate next steps.

## Verification boundary

No Lean compilation or external submission was run. Source correspondence, exact detector comparisons, finite exhaustive checks, official metadata validation, archive integrity, and visual PDF inspection are recorded in `VERIFICATION.md`. The directory remains a research draft and its catalogue status should stay partial.
