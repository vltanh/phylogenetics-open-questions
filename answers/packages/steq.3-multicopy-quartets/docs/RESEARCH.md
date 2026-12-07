# Sources and verification

Saha et al. Section 5, p. 15, asks for a multicopy extension. Sections 2.1 and 2.2 give raw separated-quartet counts and mean distances over loci containing each focal pair. The prototype uses absent entries for uncovered pairs. Section 2.4 gives a separate normalization and is outside the raw counterexample. [STEQ preprint](https://doi.org/10.64898/2026.02.27.708511)

Han and Molloy's TREE-QMC Eq. (2) gives the same product of inverse multiplicities in uniform normalization. The weighted follow-up describes multicopy and nonbinary input and gives product normalization in Appendix A, Eqs. (4)–(5). The draft uses those representative weights for STEQ separation and exact query profiles. [TREE-QMC](https://doi.org/10.1101/gr.277629.122) [Weighted TREE-QMC](https://doi.org/10.1093/sysbio/syaf009)

Markin and Eulenstein's Theorems 4.1 and 4.2 establish the strict conditional quartet mode after sampling one extant copy per covered species, with true gene trees under DLCoal. Wu et al.'s Q-RAND Theorem 2 gives vertex search with the stated query order given correct quartets. The draft combines this query pattern with simultaneous modal control for the multicopy representative averages. [Markin and Eulenstein](https://doi.org/10.1093/bioinformatics/btab414) [Q-RAND](https://doi.org/10.1186/1748-7188-3-1)

Rhodes's Theorem 2 gives the affine relation between the quartet metrization and the raw separation count on a binary tree. Remark 17 gives the six-species MSC counterexample and a continuity argument for finite positive edges. The draft gives explicit rational survivals and exact quartet sums for that construction. The raw output can have zero pendant lengths, while Rhodes's metric uses a positive shift. [Rhodes](https://doi.org/10.1109/TCBB.2019.2917204)

The checker compares raw and queried scores with direct copy enumeration, checks centroid reconstruction and coverage, and replays the rational counterexample. It also checks that quartet queries require distinct species and that the raw dissimilarity of a cherry pair can be zero. Lean verifies the local arithmetic and the weighted sum given graph incidence. The geometric, algorithmic and probability arguments appear in the manuscript.

Prottoy Saha and colleagues formulated the question. The-Anh Vu-Le directed the research.
