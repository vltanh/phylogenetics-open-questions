# Research record

## Selection
Catalog questions.tsv, blob 50a1da98a46b37e1828da75c20c819fc547e8276, row farach1995.1 (theoretical, open, no draft). Among 826 open theoretical problem rows with no draft, this one is precise, long-standing, and relevant to distance-based tree estimation. PR search for farach1995 returned #152 for .2, not .1. Default-branch code search for farach1995.1 surfaced the earlier GENE_TREE_ESTIMATION_ROUND2 ledger, which explicitly parked the one-sided bridge, and the related .2 research record. We intentionally revisit the parked route with a direct reduction, not a duplicate of .2.

## Literature
Read the original STOC 1993 precursor, section 7, via https://www.researchgate.net/publication/225928856_A_Robust_Model_for_Finding_Optimal_Evolutionary_Trees ; journal DOI 10.1007/BF01188585. Read the 1997 report of Agarwala et al. pages 8–10 (Section 5, including figures): https://www.dcs.warwick.ac.uk/reports/cs-rr-330.pdf ; journal DOI 10.1137/S0097539795296334. Its symmetric 3-approximation and hardness below 9/8 are established. The 2022 SWAT survey DOI 10.4230/LIPIcs.SWAT.2022.3 covers symmetric fitting. Searches included "minimum increment to additive", "minimum increment" "additive" "Agarwala", "minimum increment" "additive" infinity hardness, and original title. Ma, Wang and Zhang (1999), Section 3, report one-sided NP-completeness and prove a quadratic-time factor-three approximation. This variant adapts Agarwala et al.’s gadgets and shares the witness matrix with #500 and #519. [Ma, Wang and Zhang (1999)](https://doi.org/10.1023/A:1009837726913).

## Avoided pitfall
The earlier attempt tried subtracting a uniform pendant offset. It can create negative edges and fail metricity. We do not change any witness metric by subtraction. We complete a nonnegative input matrix directly and use four-point inequalities for soundness.

## Scope
Complete mathematical proof in the original arbitrary nonnegative dissimilarity model. Strict metric inputs remain outside the claim. The Lean proofs cover the complete constructive pair-interval table, the quantitative soundness and interval-shift arguments. Graph realization, standard tree-metric facts and complexity-theoretic steps are described in the paper, not formalized. Executed exact witness checks: 2,250,192 comparisons; tested Git blob f4f98036ff533808f9285549c0d7059e6682aac5 equals remote blob. The pinned Lean build and local axiom audits passed for all eight targets. Comparator, NanoDa and human review remain pending.
