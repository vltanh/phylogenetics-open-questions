# Research record for `xu2023.3`

## Selection and result

The 2023 catalogue question asks whether distance sets, logDet, and other distances identify the tree of blobs. The recorded partial answer covers logDet on ultrametric networks; nonultrametric networks and distance sets are not covered. This branch was selected because a concrete finite substitution model permits exact counterexample calculations, and a genuine same-data obstruction would rule out every procedure using the affected population summaries.

An initial search for a failure of four-point reconstruction was insufficient: an algorithm can fail even when another method identifies the target. The successful route constructs an exact collision between a triangle-with-cherry network and a four-cycle. It was strengthened from one rational point to an open set in all nine reduced triangle parameters, to a necessary and sufficient core condition after pendant attenuation, to an explicit fourth-order separation, and to common pendant decorations.

The model was fixed before interpreting the result: independently choose one displayed tree at a site, then evolve a stationary JC process with fixed positive edge lengths. No clock, coalescence, or shared-time constraint is assumed. This is a negative result for the nonclock substitution-distance direction, not a complete solution of every model or data type named in the catalogue.

## Primary-source comparison

| Source | Relevant boundary |
| --- | --- |
| [Xu and Ané (2023)](https://doi.org/10.1007/s00285-022-01847-8), also [arXiv:2110.11814](https://arxiv.org/abs/2110.11814) | Original question and average path-distance results. Logarithms of average substitution attenuations are different observations. |
| [Allman, Baños, and Rhodes (2022)](https://doi.org/10.1007/s00285-022-01734-2), [open text](https://pmc.ncbi.nlm.nih.gov/articles/PMC9192096/) | LogDet identifiability under a coalescent and ultrametric assumptions absent from this construction. |
| [Rhodes, Baños, Xu, and Ané (2025)](https://doi.org/10.1016/j.aam.2024.102804), [open text](https://arxiv.org/html/2402.11693v2) | Section 6.3 has the positive clock-based logDet tree-of-blobs result. It does not establish the unrestricted nonclock statement refuted here. |
| [Gross and Long (2018)](https://doi.org/10.1137/17M1134238) | Full sequence-pattern network identification; the explicit fourth-order gap explains compatibility. |
| [Englander et al. (2025)](https://doi.org/10.1101/2025.04.18.649493) | Full JC site-pattern identifiability at level 2, a richer observable than pair marginals. |
| [Currie et al. (2026)](https://arxiv.org/abs/2606.26673) | Triangle orientation and semialgebraic identifiability. The abstract and bibliographic record were consulted; full text was inaccessible. Three-taxon triangle ambiguity alone does not supply the different reduced blob trees or four-cycle alternative constructed here. |
| [Repository PR 49](https://github.com/vltanh/phylogenetics-open-questions/pull/49) | Generic average-distance identifiability on a fixed topology; distinct observation model. |
| [Repository PR 24](https://github.com/vltanh/phylogenetics-open-questions/pull/24) | A finite-law logDet triangle matrix bound, not a nonclock pair-array collision between distinct blob trees. |

The literature search found no exact predecessor for the open triangle/four-cycle pair-array collision. That is a bounded search outcome, not a claim of an exhaustive novelty audit. The 2026 triangle preprint particularly merits full-text review before journal submission. No source authors were contacted and no endorsement is claimed.

## Verification and review

The authoring agent derived the inverse map and finite graph/path certificates. The coordinating agent independently checked the rational collision and fourth-order separation and proposed the open-source-family strengthening. A third agent reviewed the revised Lean algebra, strict polynomial region, Mathlib lemma names, and literal path/parity correspondence. Its suggested square-order lemmas were adopted to avoid depending on nonlinear tactic discovery of composite inequalities.

The independent Python checker uses actual directed switchings, tree pruning, exact rational site-pattern probabilities, and marginalization. It does not merely re-evaluate a claimed summary formula. Seven symbolic identities were checked independently, including the general inverse and fourth gap. Source and metadata checks compare the independent Challenge, Solution, and library statements without running Lean. All seven PDF pages were rendered and visually inspected.

## Remaining work, in priority order

1. **Complete model-overlap characterization at fixed pendants.** `F>k` is necessary and sufficient after additional pendant attenuation. The displayed sufficient inequalities are not asserted necessary for each original pendant tuple.
2. **Positive nonclock subclasses.** Characterize assumptions on rates or on hybrid-descendant structure that rule out `F>k` or otherwise restore blob-tree identification from logDet. Any such theorem must exclude the explicit open family.
3. **Network coalescent version.** The present fixed-edge displayed-tree model has no incomplete lineage sorting; transferring either obstruction or positive result requires a separate calculation.
4. **Distance sets.** The set of displayed path distances is richer than their JC mixture transform. No result for this part of the question is claimed.
5. **Compilation and submission review.** Run the pinned Lean project, full audit, Comparator, and NanoDa when compilation is desired; obtain human mathematical review and finish the full-text novelty check. The supplied files make these checks concrete but do not claim they occurred.
