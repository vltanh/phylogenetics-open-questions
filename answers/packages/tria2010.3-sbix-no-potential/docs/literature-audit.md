# Literature and question audit

Checked 29 November 2026. This is a targeted check, not an exhaustive novelty certification.

## The exact author-stated question

Tria, Caglioti, Loreto and Pagnani (2010), *A Stochastic Local Search Algorithm for Distance-Based Phylogeny Reconstruction*, Molecular Biology and Evolution 27, 2587–2595, DOI [10.1093/molbev/msq154](https://doi.org/10.1093/molbev/msq154).

- The published PDF on the authors' institutional website was read: [ISI PDF](https://www.isi.it/wp-content/uploads/2024/01/stochastic-local-search-algorithm-for-distance-based-phylogeny-reconstruction_mol_biol_evol-2010-tria-2587-95_1392031132.pdf).
- Page 2590, equations (2) and (3), defines exactly the frustration and weighted cost implemented here.
- Page 2590, “Remarks on the Cost Definition,” distinguishes exact integration of local cost changes from a global functional that preserves their signs, and leaves the latter open.
- The final paragraph of the same section specifies the leaf-depth convention so that every rooted subtree has total Pauplin weight one. The formal recursive average follows this convention, including weight one for a singleton subtree.
- The `k = 5` setting is the authors' principal experimental setting. Our result is for this exponent, not all positive exponents.
- The arXiv precursor [1002.1100](https://arxiv.org/abs/1002.1100), Section II.F, states the same sign-functional question. The published version is the definition authority used for the certificate.

## Background and later work checked

- Pauplin (2000), *Direct Calculation of a Tree Length Using a Distance Matrix*, DOI [10.1007/s002390010065](https://doi.org/10.1007/s002390010065): the original weighted tree-length expression. Its abstract and bibliographic record were checked; the manuscript uses it only for background attribution.
- Desper and Gascuel (2002), *Fast and Accurate Phylogeny Reconstruction Algorithms Based on the Minimum-Evolution Principle*, DOI [10.1089/106652702761034136](https://doi.org/10.1089/106652702761034136): balanced subtree weighting and NNI optimization. Its abstract and bibliographic record were checked; its objective is different from positive-exponent SBiX.
- Lefort, Desper and Gascuel (2015), *FastME 2.0: A Comprehensive, Accurate, and Fast Distance-Based Phylogeny Inference Program*, DOI [10.1093/molbev/msv150](https://doi.org/10.1093/molbev/msv150): the indexed article excerpts were inspected for the distance-based BME/NNI context; direct retrieval of the full publisher page was blocked by its redirect. No SBiX sign-functional result was identified in the inspected material.
- Searches using combinations of “SBiX”, “global functional”, “potential”, “cycle”, and the original article title returned the original discussion but no later resolution of the precise sign-functional question. This does not establish exhaustive novelty.

## Scope decision

The package proves an explicit negative instance of the general existence question, with a strict metric and the published rule at `k=5`. Any potential on the entire tree space would restrict to the four displayed actual trees and yield an impossible strict-order cycle. The result does not claim that every positive exponent fails, that six taxa is minimal, or that a particular randomized scheduler fails to terminate with positive probability.
