# Audit

- Catalogue ID and title checked in questions.tsv; no existing draft/known answer in that row at the inspected revision. Exact-ID and minimum increment/additive tree fitting searches across all PR states returned no matches.
- Original question: https://doi.org/10.1007/BF01188585 and STOC 1993 Section 7 (https://doi.org/10.1145/167088.167132).
- Prior symmetric reduction: https://doi.org/10.1137/S0097539795296334; read Theorems 5.1 and 5.2 and A/B/C gadget pages 7–10 of https://www.dcs.warwick.ac.uk/reports/cs-rr-330.pdf. The older proof uses symmetric tolerance; this draft proves the one-sided gap from the unchanged lower bounds and relaxed upper bounds.
- Prior increment literature: https://doi.org/10.1023/A:1009837726913, author copy Section 3 states NP-completeness citing Wu et al. and factor-three approximation. Reference is COCOON 1998, https://doi.org/10.1007/3-540-68535-9_34. The full cited hardness proof was not available to verify. No claim of priority for NP-completeness or the gap.
- Key soundness check: in false_pair_radius, if common prefix w reaches the shorter midpoint depth, midpoint distance equals |a-b| ≤ 1+δ, contradicting ≥2−2δ. Otherwise s=a+b−2w; cancellation yields Z≤11+δ+b−ell−s≤4δ. Two clause points at radius ≤4δ contradict separation 2 if δ<1/4.
- Completeness audit uses ray flips, variable relabeling and within-clause permutation symmetry; the mathematical proof covers all sizes. The shipped Python checker passed all 864,000 pair bounds. An additional exact comparison with #500 checked 76,800 pair entries on all sign patterns and clause overlaps, confirming the same witness matrix in both packages.
- The pinned build and local axiom audits passed for `clipped_complete`, `encoded_gap` and their supporting proofs. The manuscript supplies the graph realization, star completeness construction and complexity argument. The Challenge has two intentional proof holes. The default Lean kernel accepted both targets in Comparator. NanoDa replay is pending.

JS exhaustive audit: PASS (864000 pair checks).
