# Selection, primary sources, and remaining work

## Selection

Selected `durand1996.2` from the **Alignment optimization** family of `questions.tsv` at repository base `0960bcc7ac47dc7e28b8be676aaefecac5665507`. The row refers to a 2002 chapter whose earlier version is DIMACS report 96-53 (1996). It asks for precise mathematical properties relating approximate objective values to alignment interpretation. We prioritize a concrete uniform negative theorem over a vague proposed definition.

Existing main-branch directories and all-state GitHub PR searches for `durand1996` and `wheeler1996` returned no attempted question package when screened on 29 November 2026. Earlier alignment work on Ukkonen normalization, concave gaps, metric A* bounds, Gusfield MST certificates, greedy traces, star-guide hardness, bounded leaf medians, pseudocounts, parametric alignment, and normalized-SP parameterization was excluded.

## A parked older candidate

`wheeler1996.2` initially appeared promising. The 1996 paper conjectures that root dependence is related to nonunique ancestral choices. However, Wheeler's 2002 follow-up explicitly describes discarded locally suboptimal ancestral states and a rerooted example in Sections 4 and 5.2, Figures 12–13. We did not package this existing explanation as a new answer.

- [Wheeler (1996), original paper](https://doi.org/10.1111/j.1096-0031.1996.tb00189.x).
- [Wheeler (2002), *Optimization Alignment: Down, Up, Error, and Improvements*, pp. 55–69](https://www.amnh.org/content/download/55201/865442/file/optimization-alignment-down-up-error-and-improvements.pp.-55-69.-in-r.-desalle-g.-giribet-and-w.-wheeler-eds.-techniques-in-molecular-systematics-and-evolution.-birkhaeuser-verlag-basel-switzerland.pdf).

## Sources actually examined

1. **Durand and Farach-Colton (2002).** [Author-hosted chapter](https://www.cs.cmu.edu/~durand/papers/durandFarachColton02.pdf), especially Section 3; [DOI](https://doi.org/10.1007/3-540-45692-9_2). The source separates score smoothness from consistency and already notes that ties can mask different interpretations. Our optimum is unique, and our error measure is labelled reference homology.
2. **Durand and Farach (1996).** [DIMACS TR 96-53 record](https://archive.dimacs.rutgers.edu/TechnicalReports/abstracts/1996/96-53.html). This explains the catalogue ID's earlier year.
3. **Waterman (1983).** [Author-hosted paper](https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-047.pdf), [DOI](https://doi.org/10.1073/pnas.80.10.3123). This establishes the long history of examining near-optimal alignments; we do not claim that idea as new.
4. **Smoot, Guerlain, and Pearson (2004).** [DOI](https://doi.org/10.1093/bioinformatics/bth013). Alternative-alignment visualization and the distinction between scoring and biological alignment are prior work.
5. **Blackburne and Whelan (2012).** [Article](https://academic.oup.com/bioinformatics/article/28/4/495/212883), [DOI](https://doi.org/10.1093/bioinformatics/btr701). Its reference-pair comparison and treatment of labelled residues justify our concrete interpretation measure. We explicitly avoid calling reference loss a symmetric metric.

Searches also included the combinations “near-optimal”, “unique optimum”, “homology”, “approximation guarantee”, and the source authors. No previously published theorem matching the complete fixed-binary-alphabet/two-run-distinct-input/unique-optimum/arbitrary-k/exact-ratio/complete-loss statement was located in the sources examined. This finite search is not an exhaustive novelty certification.

## Established

- A strict excess bound for arbitrary equal-length pairwise alignments, obtained from C counts and one-sided gaps.
- The unique ungapped SP optimum of the entire family, over every valid matrix alignment.
- Explicit valid shifted matrices, exact costs, and exact loss of labelled reference pairs.
- An arbitrary-k family whose cost ratio is `1+1/r` and loss fraction is exactly `1` for each integer `r≥1`.

The input words each have at most two constant runs over the binary DNA alphabet `{C,G}`. The argument needs neither duplicate words nor an expanding alphabet, a chosen resolution of ties, supplied nonstandard distance tables, or a fixed number of rows.

## Not claimed and next useful questions

- The source's overall question is **partial**, since a general classification of smooth objectives is absent.
- Statistical consistency under a fixed stochastic model is not addressed. Growing adversarial data sets do not establish such inconsistency.
- A particular approximation algorithm may avoid this family of bad candidates; we rule out a guarantee based on its multiplicative score certificate alone.
- Useful positive guarantees should make a repeat restriction or a score/homology separation hypothesis explicit.
- The periodic-motif, weighted-scoring, and factorial-many-witness extensions were considered but excluded from the final theorem scope to keep paper and Lean complete and identical.

## Verification boundary

Lean proof bodies were drafted and source-reviewed against the pinned Mathlib API. No compilation, kernel, comparator, or NanoDa run is asserted. The independent DP and direct matrix checks are supplemental evidence. The repository package is ready for the next compilation/review stage and is not an external Palomar submission.
