# Selection and source audit

Question: `allman2011-mixtures.4` (2011), extension of the unmixed-model/two-tree-mixture containment beyond Jukes--Cantor.

## Why this question

The source asks for a broader model class rather than an isolated numerical example. The local JC construction has a finite partition description, making an arbitrary-state extension and exact fibre characterization accessible. The new target is mature (2011), unrestricted in the size of attached trees, and provides explicit rational parameters.

## Prior-work exclusions

- Kruskal 1977 circuit-length questions were abandoned immediately after the parent located an earlier repository attempt. `length` in that paper is arithmetic circuit length, not tensor rank.
- Durden 2019 four-leaf k-mer identifiability was excluded because PR #27 already treats it.
- Allman 2009 rank-diagnostic question was not selected because the catalogue marks it experimental and generic rank-threshold diagnostics alone would not be a strong theoretical result.
- GitHub PR search for `allman2011-mixtures` and `rhodes2012` returned no hits during selection on 2026-11-29. This does not prove that no unpublished or unindexed work exists.

## Primary sources inspected

1. Allman--Petrovic--Rhodes--Sullivant (2011), Theorem 22 and the closing paragraph of Section 5. https://arxiv.org/pdf/0909.1854 ; https://doi.org/10.1109/TCBB.2010.79 . The original theorem concerns a five-taxon JC variety containment and explicitly asks about other models.
2. Allman--Rhodes--Sullivant (2012), Theorem 4 and its proof. https://arxiv.org/abs/1202.2396 ; https://doi.org/10.1093/sysbio/sys064 . Gives the JC two-contraction construction on any tree via a local three-leaf calculation. This construction and the attachment strategy are prior work.
3. Casanellas--Steel (2017), Sections 2, 4, 5, 8. https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/mixtures.pdf ; https://doi.org/10.1007/s00285-016-1055-8 . Gives equal-input/random-cluster equivalence and linear mixture spaces. The paper does not state the two-contraction identity or its two-component fibre classification.

## Established mathematics

For an equal-input three-star with survival parameters `a,b,c` in `(0,1)`, let `A,B,C` be the three pair-only partition probabilities, `D=abc` the all-connected probability, and `E` the all-separated probability. Then `ED-A(B+C)=abc(1-a)(1-b)>0`.

Every strictly positive mixture of the two specified contractions is uniquely parametrized by

`u in (0,AB/E) union (D-AC/E,D)`.

The intervals are disjoint, and the paper gives the exact rational formulas for every parameter. This classification is distribution-level when three states have positive probability or two positive-mass states have unequal probabilities. Existence holds for every finite alphabet and even at the boundary-partition level before states are assigned. Common finite conditional attachments preserve the identity, so the construction applies to trees of unrestricted size.

## Contribution and limitations

The equal-input/F81 extension and full local two-interval fibre appear absent from the checked sources; publication priority remains unverified beyond that search. The 2012 JC result is credited rather than presented as new. The result uses two contractions, hence two zero-length edges in the original refined topologies. Retained local edges are strictly positive and finite. It does not establish general K2P/K3P/GTR/GM containments, generic nonidentifiability of two-tree mixtures, or a full fibre after information-losing attachments. Those directions remain open here.

## Verification boundary

The finite random-cluster polynomial model is formalized directly, matching the manuscript. The equivalence to a continuous-time stochastic process is a cited foundational result, not a Lean claim. Lean source review and exact rational tests are provided; compilation, elaboration, axiom execution, Comparator, NanoDa, and external submission are not performed.
