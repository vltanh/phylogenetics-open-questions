# Lean draft

| Declaration in NearestVersusNJ | Manuscript claim | Unfinished work |
| --- | --- | --- |
| treeSeparation | Lemma 1 | Quartet determination for compatible split systems and the four-entry estimate |
| objectiveGuarantee | Theorem 2, sufficient bound | Apply separation and the triangle inequality to the approximation condition |
| objectiveEndpoint | Theorem 2, endpoint | Build the four wings and the perturbed quartet and prove optimality |
| objectiveSharp | Theorem 2, positive wrong fit | Add the incompatible positive refinement and bound its error |
| uncappedHierarchy | Theorem 3, uncapped hierarchy | Prove rooted triple comparisons and the bottleneck-level correspondence |
| pivotMetricGuarantee | Theorem 3, clipped lower bound | Derive the shift bound and preservation of positive internal levels |
| pivotCollapse | Theorem 3, open counterexample | Check the explicit split metrics and prove openness |
| finiteWitness | Theorem 4, finite alignment | Prove the sign-pattern moment identity and approximate by integer counts |

The quantitative norm is a finite supremum. The objective comparison quantifies over all compatible split systems with nonnegative weights, which gives the infimum formulation in the paper. The topology signature uses resolved quartets, so zero internal lengths do not contribute a split. Rooted triples specify the uncapped binary hierarchy relative to the pivot. The finite target is the deterministic alignment-existence part. NJ's published guarantee, the probability statement that uses full support of the Cavender–Farris model, and the equivalence with the published DLCA formulas are handled in the paper.

The library has eight explicit proof placeholders and no project-defined axioms. The Palomar Challenge states the same declarations and the Solution points to the corresponding library targets. The Lean toolchain, Mathlib commit and transitive dependency revisions are pinned. This draft has not been elaborated, and the Comparator has not been run.
