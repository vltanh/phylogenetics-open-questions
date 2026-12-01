# Sources and attribution

## Original question and search space

- Manuel Lafond and Celine Scornavacca, **On the Weighted Quartet Consensus Problem**, *Theoretical Computer Science* 769 (2019), 1–17, [DOI](https://doi.org/10.1016/j.tcs.2018.10.005). Catalogue item `lafond2019.2` points to Section 5.3, after Corollary 1.
- The authors' [arXiv preprint](https://arxiv.org/abs/1610.00505) and [CPM 2017 paper](https://doi.org/10.4230/LIPIcs.CPM.2017.28) supply accessible primary text. The factor-two proof compares the optimum with the best input; the open question asks whether recombining input splits permits a better universal factor.
- Siavash Mirarab, Rezwana Reaz, Md. Shamsuzzoha Bayzid, Théo Zimmermann, M. S. Swenson, and Tandy Warnow, **ASTRAL: genome-scale coalescent-based species tree estimation**, *Bioinformatics* 30 (2014), i541–i548, [DOI](https://doi.org/10.1093/bioinformatics/btu462). This is the original dynamic-programming search space over a supplied split set.

The theorem here fixes the supplied set to the union of the input splits. It does not transfer automatically to later split augmentation heuristics.

## Credited background versus new contribution

The journal version already gives a nonexact instance in Figure 4. Its four eight-taxon inputs contribute 280 quartet votes. The reported agreement scores are 176 with input splits and 180 unrestricted, giving a WMQI cost ratio of 104/100. The authors also report that their augmented heuristic recovers the optimum on this example. The sharp supremum studied here concerns the input-split restriction in Corollary 1. [Journal author manuscript](https://hal.science/hal-02154302/document).

The Hamming triangle inequality, quartet determinacy, compatibility of tree splits, binary hierarchy maximality, and metric medoid bound are background. The best-input approximation is credited to Bansal, Dong and Fernández-Baca. [Comparing and aggregating partially resolved trees](https://doi.org/10.1016/j.tcs.2011.08.027). The draft provides elementary arguments or proof source for the uses it makes of them. No novelty is claimed for those facts or for the ASTRAL dynamic program.

The proposed contribution is the explicit leaf-relocation family, its forced-crossing lower bound against all eligible split recombinations, exact optimum formulas, uniqueness for `k≥4`, fixed-`k` sharpness, and the quantitative polynomial-size family. These are research-draft claims, not an assertion of peer-reviewed priority. The source and repository review did not identify a prior resolution of this catalogue question.

## Submission layout

The directory structure and pinned Lean/Mathlib environment follow the repository's `fischer2025-perfect.3-fixing-taxon-extremum` package. The formalization metadata uses Palomar v0.4. The independent Challenge duplicates definitions rather than importing the proof library, and the Solution does not import the Challenge.
