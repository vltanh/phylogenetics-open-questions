# Literature and repository selection record

Search date: 29–30 November 2026. Selected question: susko2004.4, from the Statistical consistency and model misspecification family of questions.tsv.

## Repository search

The shared audit read the complete family (96 rows, 75 theoretical), screened all 286 available open and closed PR titles/bodies, and inspected the root directory trees of 307 available branches, with no branch-read errors. Before work, susko2004.4 had no exact-ID PR hit and no question-directory hit. This is evidence of no retrievable prior attempt; it is not a claim to have inspected every historical deleted file.

[PR #11](https://github.com/vltanh/phylogenetics-open-questions/pull/11), susko2004.1, is related but excluded. Its full nine-page draft was read at PR head 3a4e23867f. It proves fixed single-rate K80/HKY/TN93 underestimation and spectral optimum brackets. It does not address fixed continuous-gamma correction curvature or its two-atom phase diagram. No result is submitted for susko2004.1.

The machine-readable family audit is selection-audit.json. It also records the other excluded prior attempts and selection priorities.

## Primary literature and what it already establishes

| Source | Evidence inspected | Consequence for this draft |
|---|---|---|
| [Susko, Inagaki and Roger 2004](https://doi.org/10.1093/molbev/msh159), Molecular Biology and Evolution 21, 1629–1642 | Original paper, especially pp. 1632–1634 and discussion p. 1640; publisher text/PDF | Source question; concavity and convexity can create different topological inconsistencies. Convex examples and the broader motivation are old. |
| [Soubrier et al. 2012](https://doi.org/10.1093/molbev/mss140), Molecular Biology and Evolution 29, 3345–3358 | Publisher full indexed text, equation (10), Theorem 1, appendix; abstract cross-check | Closest prior work. Arbitrary discrete true rates fitted by a continuous gamma correction, local variance criterion, divergent relative distance for positive finite support, and both bias directions are already known. |
| [Waddell and Steel 1997](https://doi.org/10.1006/mpev.1997.0452), Molecular Phylogenetics and Evolution 8, 398–414 | Publisher metadata and primary-paper record | Classical Laplace-transform rate-mixture corrections. |
| [McTavish, Steel and Holder 2015](https://doi.org/10.1016/j.ympev.2015.07.027), Molecular Phylogenetics and Evolution 93, 289–295 | Author manuscript and published record; [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/twisted.pdf) | General nonlinear-correction inconsistency consequences are already established. No new general tree inconsistency theorem is claimed here. |
| [Ferretti et al. 2026](https://doi.org/10.1093/sysbio/syag037), Systematic Biology, published 20 May 2026 | Official full paper independently inspected by audit agent | Bias from the discretised gamma model is adjacent work. Its continuous-true/discrete-fitted direction and multi-taxon analysis are different from the present finite-true/continuous-fitted pairwise correction. |

Retrieval included publisher search results when the publisher's direct page or PDF intermittently returned access errors. Soubrier's full indexed article and appendix, not merely its abstract, were inspected. The candidate was narrowed in response: the correction formula, initial variance comparison, divergent g(t)/t tail, and existence of either bias are explicitly attributed to that paper.

## Proposed contribution and remaining uncertainty

The proposed addition is the complete sign diagram of the actual second derivative for two true rate atoms, including the exact threshold, two roots, all initial-odds cases, t = 0 zeros, threshold tangency, the invariant-atom boundary, and crossing times. The finite-support extension gives an explicit finite-distance sufficient condition for g'' > 0 and a closed-form tail time. A subsequent extension removes the two-atom restriction for finite rational true rate laws through an exact polynomial reduction and full root/sign classification. We did not locate these exact statements in the screened literature. Their short algebraic proofs do not themselves establish novelty; review may still identify earlier equivalent results.

The extension's searches included "phylogenetic gamma correction finite rate mixture curvature polynomial Sturm", "gamma distance correction polynomial phylogenetic", and "evolutionary distance Sturm". They found no equivalent finite-support curvature classifier. The algebraic primitive is classical: Basu, Pollack and Roy, Algorithms in Real Algebraic Geometry, second edition (2006), Section 2.2.2; see [the author's book page](https://www.math.purdue.edu/~sbasu/). The executable uses [SymPy's documented exact polynomial operations](https://docs.sympy.org/latest/modules/polys/reference.html). Polynomial root isolation and Sturm's theorem are credited as prior tools, not new mathematical contributions. The broader finite-true/finite-fitted CAD route was considered but not pursued.

Representative queries included:

- "concave" "distance" "misspecification" "Susko"
- "msh159" "convex" "assumed"
- phylogenetic distance "curvature" gamma rate distribution
- "distance" "two-rate" "gamma" "concave" phylogenetic
- "two-point" "rates" "gamma" "phylogenetic" distance
- "phylogenetic" "tilted" rate distribution
- "Soubrier" "2012" "curvature"
- "The Influence of Rate Heterogeneity among Sites" "gamma" "Appendix"

## Parked candidate

Cavender1981.2 was screened and is not a repository duplicate: the available prior Cavender directory addresses .4 (PR #177). The exact test-size problem depends on equations (5) and (7) of the original paper; those defining equations were not recovered from accessible material. No theorem about the requested test was established. Work was parked before substituting a different Poisson or likelihood-ratio problem, and effort moved to the precisely specified Susko correction. The lack of retrieved equations, rather than mathematical hardness or a prior solution, was the stopping reason.

## Scope guards

The fitted gamma law is continuous with a fixed shape β. The true law is finite. The pairwise Laplace coordinate is natural for equal-input models such as JC69. This is not a result for the standard finite-category gamma approximation, joint estimation of β, general HKY/PAM likelihoods, or arbitrary matrices with multiple nonzero eigenvalues. Positive/negative curvature is not the same as over-/underestimation. The broad catalogue question remains Partial.
