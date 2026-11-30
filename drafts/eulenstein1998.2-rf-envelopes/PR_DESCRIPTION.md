## Problem and result

Question `eulenstein1998.2` asks how duplication-based measures relate to conventional cluster disagreement. This PR adds only `eulenstein1998.2-rf-envelopes/` and marks the question **Partial**, with the scoped results **Claimed** pending specialist review.

For rooted binary gene and species trees with the same distinct taxa and `k = RF/2`, the draft gives sharp upper bounds `M,C ≤ k(k+3)/2` and `L ≤ k(k+5)/2`. Equality in any bound is characterized by one nontrivial common-cluster component whose species tree is a caterpillar and whose every internal gene node maps to the species root. Explicit actual trees attain all three bounds for every `n ≥ k+2`.

The proposed novelty is the exact RF-conditioned envelopes and equality cases. Original reconciliation identities, Zheng–Zhang's common-cluster/logarithmic-equivalence framework, bijective diameters and general loss diameters are credited prior work. Full-text access to some diameter papers was limited; the audit records that boundary.

### Earlier candidate already answered

The initial question `eulenstein1998.1` is answered in the literature: Ma, Li and Zhang, *From Gene Trees to Species Trees* (2000), DOI https://doi.org/10.1137/S0097539798343362, explicitly say in their publisher abstract that their linear-time duplication-associated loss computation answers the 1998 question. This PR does **not** claim a new solution to that earlier row. The full paper/output representation was not obtained, so the draft does not overinterpret its bound as an expanded-event-list guarantee.

## Proof and deliverables

The actual-tree proof uses the exact identity `M+Q+2n−2=Sackin(S)+E`, then derives component inequalities and their complete equality cases. Strict quadratic aggregation yields the RF-conditioned bounds.

The Lean RF theorem explicitly takes an `RFDecomposition` certificate containing concrete components and additive identities. It assumes no component score bound. The general recursive constructor is not formalized; the paper credits the published RF/D/L framework and explains the local original-intermediate path argument. Component inequalities/equality, actual witness RF counts, common-pendant invariance and arbitrary-size witness induction are concrete tree proofs.

The directory includes a six-page PDF/TeX paper, exact paper–Lean map, complete draft Lean sources, a standalone seven-target Challenge/Solution, comparator configuration, pinned dependencies, schema-validated v0.4 metadata, independent checks, a reproducible ZIP and SHA-256 manifests. It follows `fischer2025-perfect.3-fixing-taxon-extremum`.

## Validation and remaining scope

Independent checks pass for 11,260 exhaustive ordered pairs through five taxa, 400 deterministic random pairs on six to nine taxa, and witnesses for every `0 ≤ k ≤ 40` with three padding steps each. They compare the LCA loss formula with independent duplication-associated annotation, independently compute lineage occupancy, and check the full common-cluster sums and upper equality characterization. Crossings use the published `C=L−D` identity.

**Lean is source-reviewed and uncompiled.** All seven target statement types and copied definitions match; source audit finds no admissions outside intentional Challenge holes or custom axioms. No elaboration, kernel check, extracted axiom list, Comparator/Nanoda run, human proof certification, or Palomar submission is claimed. The PDF was rendered and reviewed; archive construction is byte-reproducible.

The full attainable score-tuple range, multicopy/nonbinary extensions, general decomposition construction in Lean, and specialist novelty review remain outside this partial result.
