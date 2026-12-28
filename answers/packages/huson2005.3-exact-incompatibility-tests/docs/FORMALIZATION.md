# Formalization guide

[Manuscript](paper.pdf) · [Result map](theorem-map.tsv) · [Declaration audit](../lean/scripts/Audit.lean) · [Build and replay](../VERIFICATION.md)

## Sequence experiment

[SiteDefs](../lean/SplitTest/SiteDefs.lean) uses a law on a finite type, normalized nonnegative masses `p`, a site feature matrix `X`, and a sample `Fin n → A` with product mass `iid n p`. A site can be the observed pattern or the generating increments. Pair features use only the observable states in the sequence examples. Within-site entries can be dependent. `Ties` excludes a unique low pairing in every ordering of distinct taxa. `Margin` places both competing products above the low product by at least the given gap. `scan` is an existential event over certified strict separations.

[BoundedSample](../lean/SplitTest/BoundedSample.lean) uses a finite probability mass function and the bounded-variable sub-Gaussian moment estimate from Mathlib. Products of independent draws turn it into a tail bound. [Scan](../lean/SplitTest/Scan.lean) controls the entire null table and only the witness entries under the alternative. [Threshold](../lean/SplitTest/Threshold.lean) converts this into the analytic budget. [Precision](../lean/SplitTest/Precision.lean) uses the score range and the geometry of the intervals directly.

[EqualInput](../lean/SplitTest/EqualInput.lean) works on any nontrivial finite abelian state group. A shared translation drops out of the agreement score. Resampling one coordinate preserves its joint law, so factoring each separating increment gives the mean matrix. [FourPoint](../lean/SplitTest/FourPoint.lean) and [Sequence](../lean/SplitTest/Sequence.lean) use Boolean cuts and the absence of conflicting active cuts to prove size control. For weak compatibility, a conflicting pair and positive lower bounds give a power certificate. [Mixture](../lean/SplitTest/Mixture.lean) constructs the equal mixture in the paper using an independent topology choice at each site. It proves the means and the stated miss bound for a four-state alphabet.

## Sample complexity

[BlockDefs](../lean/SplitTest/BlockDefs.lean) and [DecisionDefs](../lean/SplitTest/DecisionDefs.lean) specify observable binary site patterns and arbitrary randomized decisions. `Works` quantifies over all site laws with nonnegative pair means. Its null is the minimum-tie condition. The alternatives have at least one quartet with the prescribed product gap.

[Blocks](../lean/SplitTest/Blocks.lean) compares the star and an unknown block with overlapping flips. [Cell](../lean/SplitTest/Cell.lean) verifies the local likelihood moment by summing over words. [Likelihood](../lean/SplitTest/Likelihood.lean), [Covariance](../lean/SplitTest/Covariance.lean) and [LowerBound](../lean/SplitTest/LowerBound.lean) cover both directions of the change of measure and the two error probabilities. [Rates](../lean/SplitTest/Rates.lean) proves sufficiency and necessity in the same decision problem. The order comparison in the manuscript follows from the displayed finite bounds.

## Split scores and circle

[Main](../lean/SplitTest/Main.lean) uses a finite coordinate type and Mathlib measures. `Irreflexive` means `∀ a, ¬ E a a`. Symmetry is the implication `E x y → E y x` with universally quantified endpoints. Without measurability, the saturation and general supremum identities use the induced outer measure. Probability and independence formulas use measurable functions and `iIndepFun` as indicated in their signatures. The finite maximum can be expressed as an indexed supremum.

[Polygon](../lean/SplitTest/Polygon.lean) and [Complete](../lean/SplitTest/Complete.lean) use the interval construction of the catalogue formalization `huson2005.1` for noncrossing completion, counting and the split criterion. `labels` requires an embedding onto precisely the internal diagonals. `maximal_complete` identifies the maximal supports. [LocalTable](../lean/SplitTest/LocalTable.lean) derives the finite Bellman certificate from the general recursion. [Retained](../lean/SplitTest/Retained.lean) identifies recursive products with products over supports in both directions. [Calibration](../lean/SplitTest/Calibration.lean) proves exact size for the circle including zero probabilities.

The biological interpretation of the cuts, asymptotic comparisons, script execution, arithmetic cost and the supplied examples as input files are outside the Lean kernel. Neither experiment calibrates arbitrary data-dependent split weights.
