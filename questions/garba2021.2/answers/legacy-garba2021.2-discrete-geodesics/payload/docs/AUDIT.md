# Literature, repository and scope audit

Audit date: 2026-11-29. Starting main revision: `0960bcc7`.

## Existing work

1. **Garba, Nye and Boys (2018), Probabilistic Distances Between Trees.**
   DOI: <https://doi.org/10.1093/sysbio/syx080>. Establishes the probabilistic-distance
   viewpoint, including Hellinger distance. We do not claim that viewpoint or
   stochastic data processing as new.
2. **Garba, Nye, Lueg and Huckemann (2021), Information Geometry for Phylogenetic Trees.**
   DOI: <https://doi.org/10.1007/s00285-021-01553-x>. Original source of the question.
   Sections 2.4 and 3.3, Theorem 3.1 and Appendix D were checked. The discrete metric
   is finite and intrinsic; the paper does not prove global minimizing paths exist.
   Its definition excludes coincident leaves. Appendix D uses positive character
   probabilities for the noncollision locus.
3. **Lueg, Garba, Nye and Huckemann (2024), Foundations of the Wald Space for Phylogenetic Trees.**
   DOI: <https://doi.org/10.1112/jlms.12893>. Theorem 4.2.1 proves geodesic existence
   for the **Gaussian affine-invariant covariance metric**. This is a published
   answer to that portion of the catalogue question and must be credited in the PR.
4. **Huckemann, Mirhashemi and Nye, On the wald Space for Phylogenetic Trees.**
   <https://www.uni-goettingen.de/de/document/download/e1a4b7f3b55fcb5f0f2960581eb4a9f1.pdf/Wald_geodesics-final.pdf>.
   This survey describes the covariance embedding and remaining geometry questions;
   it does not supply the missing discrete minimizer theorem.
5. **Moulton and Steel (2004), Peeling Phylogenetic Oranges.**
   DOI: <https://doi.org/10.1016/j.aam.2004.03.003>. Edge-product topology is prior
   background. No new compactness theorem is claimed in this package.

Searches included `wald space two-state geodesic existence`, `wald discrete
geodesic complete`, `edge-product Hellinger completion`, `wald completion Fisher
discrete`, and `phylogenetic Fisher compact geodesic`. Both search systems were
used, with conclusions checked against original papers. No exact prior
regularization certificate was found; this is not exhaustive novelty assurance.

## Repository duplicates

The root task checked all fetched branches, historical identifier paths and all
286 then-visible PR bodies. `garba2021.2` had no prior attempt. Relevant exclusions:
both 2004 Tuffley questions have earlier work outside main; `lueg2024.3`, `.4`,
`.5`, and `.7` also have existing drafts. None of those is extended here. Main's
`questions.tsv` already records the Gaussian solution and the missing discrete case.

## What is actually proposed

The new package combines exact terminal-model preservation, a character-probability
floor, Hellinger contraction, a uniform angle estimate, and an explicit three-piece
path certificate with endpoint cost `2√N s`. All numbered claims have source
proofs and independent Challenge signatures. `LeafModel` is the ordinary finite
sum over an arbitrary internal joint law and terminal binary-symmetric channels;
it contains no closure axiom. No graph reconstruction theorem is silently assumed
as a new result. The standard phylogenetic interpretation is background.

## Review boundary

The main mathematical argument was reviewed independently by the parent agent.
Named Mathlib lemmas were checked in the pinned source tree, including the finite
product-sum identity, Cauchy–Schwarz, real square-root and trigonometric bounds.
The review caught and corrected the renamed `continuous_finsetSum` and
`continuous_finsetProd` APIs and strengthened an explicit multiplicative
inequality in the partition telescoping proof.

No Lean executable was invoked. Source review cannot rule out elaboration or
tactic failures. Challenge holes are deliberate goals; implementation and Solution
sources contain none. No actual axiom extraction, Comparator or NanoDa run, public
submission, acceptance, or external mathematical review has occurred.

## Final integration review

The primary agent independently checked the mathematical scope and paper-to-source
correspondence, reran the computational and static source checks, and validated the
metadata against the official v0.4 schema. All **23** independent target
signatures agree with their ordinary library and Solution declarations. The final
**5-page PDF** was rendered and every page visually inspected; the final TeX
pass reported no undefined references or overfull boxes. The submission archive
is built after these checks and verified against the final files.

This is source and mathematical review only: Lean elaboration, kernel checking,
executable axiom extraction, Comparator and NanoDa were not run.
