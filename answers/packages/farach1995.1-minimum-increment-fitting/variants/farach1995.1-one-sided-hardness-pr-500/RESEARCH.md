# Research audit — 30 November 2026

Catalogue snapshot main 1c274921c61b55d0fc9e338b1316b51c467b7685.
Row farach1995.1: 1995, theoretical open problem, distance-based inference;
source Section 10 p. 178, asks for a polynomial algorithm for one-sided
minimum-increment additive fitting in the infinity norm. Original DOI:
https://doi.org/10.1007/BF01188585.

Selection: 6598 rows, 823 open theoretical open-problem rows without linked
drafts or entries in question-paths.tsv. Older candidates include Yule
(1925), Chvatal–Sankoff (1975), and Kruskal (1977). The older questions
were not marked claimed. Farach1995.1 was selected for a precise formulation,
high impact and a tractable bridge to published hardness.

Repository audit: search_prs (all states) returned no PR matching farach1995.1.
Branch search returned a farach1995.2 near-clock branch, not this question.
Code search found prior screening in research/notes/GENE_TREE_ESTIMATION_ROUND2.md
and drafts/eickmeyer2008-geometry.3-agglomeration-counts/docs/SELECTION.md,
explicitly noting the one-sided bridge was unresolved. The sibling question
farach1995.2 has a draft and is not modified. Those notes record the initial selection context. The main question package
now records the published hardness result and proves centering and transfer
identities. This variant supplies a separate construction using the two-sided
gadgets.

Literature queries: "minimum increment additive tree L infinity Farach Kannan
Warnow complexity", "minimum increment additive tree NP-hard infinity",
"minimum increment additive Agarwala", and "Agarwala Bafna Farach Paterson
Thorup approximability numerical taxonomy 9/8 proof".
Relevant source:
https://doi.org/10.1137/S0097539795296334
and the accessible report https://www.dcs.warwick.ac.uk/reports/cs-rr-330.pdf
Section 5, Theorems 5.1 and 5.2. The two-sided reduction explicitly credits
the original open question, but its formal objective is symmetric. The
proof of Theorem 5.2 uses an extra tight center-to-hub upper bound, so we
do not assert that its numerical gap automatically transfers.

Ma, Wang and Zhang (1999), Section 3, report NP-completeness for the
one-sided objective and attribute it to Wu, Chao and Tang (COCOON 1998).
Their paper proves a quadratic-time factor-three approximation. The attribution
is based on their report and the accessible conference citation.
[Ma, Wang and Zhang (1999)](https://doi.org/10.1023/A:1009837726913).

This variant combines nonnegative clipping with a one-sided soundness
calculation using rooted shared-path lengths.
The manuscript completes the witness matrix explicitly. An independent
finite layout check exercises all nonempty satisfying truth patterns and
cross-clause pair distances; the mathematical proof is unbounded.
No exhaustive literature guarantee is made, and no authors have been contacted.

The pinned Lean build and local axiom audits passed for all eight targets.
The shipped exact witness check passed 74,496 inequalities. Independently
constructing the leaf trees and traversing their edges checked 903,264 exact
ordered-pair bounds across 96 satisfiable layouts. Metadata v0.4 validation
and manuscript rendering passed. Comparator, NanoDa and external review remain
pending.
