# Exact pairwise counts and sequence length

## What Roch asked

Sébastien Roch, [Science 327 (2010), 1376–1379](https://doi.org/10.1126/science.1182300), equation (3) and the closing paragraph, suggests that likelihood might improve the constants in sequence-length bounds. The [author copy](https://people.math.wisc.edu/~roch/research_files/extracting.pdf) gives the definition of depth on page 4 and the comparison on page 11. The constants concern asymptotic bounds at prescribed confidence. The suggestion leaves open how much a specific method loses and how much information is available in the summary itself.

In [Phase Transition in Distance-Based Phylogeny Reconstruction](https://arxiv.org/abs/1108.5781), Definitions 7 and 8 allow joint empirical state tables and Theorem 3 uses a known rate matrix and discretized branches. [Roch and Sly](https://doi.org/10.1007/s00440-017-0793-x) study maximum likelihood. The logarithmic result in their Theorem 1 uses a mesh. The statistical comparison of raw counts works even for continuous parameters. A corrected Jukes–Cantor distance carries the exact input only when the transformation is invertible on the observed counts. Saturation and rounding can remove information.

## Related recovery problems

* [Deza and Laurent, Proposition 4.2.9](https://doi.org/10.1007/978-3-642-04295-9) relate Hamming representations to sums of multicut semimetrics. [Barrett et al., Figure 2](https://doi.org/10.1007/s00285-023-01868-x) give distinct alignments with the same Hamming distances. Neither deterministic existence nor worst-case uniqueness is the probability claim of the paper.
* [Odlyzko](https://doi.org/10.1016/0097-3165%2888%2990046-5) treats the intersection of a random sign span with the cube for independent uniform entries. [Slawski, Hein and Lutsik](https://arxiv.org/abs/1401.6024) use basis-coordinate enumeration, the search technique in the decoder. [Kueng and Tropp](https://doi.org/10.1137/19M1278612) recover binary components under Schur independence. Centered letter indicators at each multistate site have a deterministic sum relation.
* [Formal Phylogenetics on pair-state tables](https://github.com/vltanh/phylogenetics-open-questions/tree/898c0de097d4265657f5f8937cf7b59d8275411c/answers/packages/roch2008.2-matrix-retains-alignment) covers raw counts for the binary symmetric model. The present result retains just one scalar per pair for any fixed alphabet. The proof handles dependence between leaves by testing additive functions on successively revealed rows.
* [Sion's minimax theorem](https://doi.org/10.2140/pjm.1958.8.171) supplies the finite prior step in the confidence argument. The application to trees uses symmetry to condition an anchor without knowing the tree and preserves the permitted lengths when joining instances.

## Scope of the search

The search of 1 January 2027 covered arXiv, Hexagon, GitHub, Zenodo, Palomar, MathOverflow, Crossref, DataCite, OpenAlex and OpenCitations. Search terms included Hamming-matrix reconstruction, alignment information, phylogenetic sequence-length constants, metric rigidity, binary component decomposition, partition overlap and co-association matrices. Citation searches followed Roch, Roch and Sly, the binary factorization literature and the alignment example. Some arXiv API calls were rate limited. Direct article copies and indexed searches supplied the relevant texts. The search establishes the cited comparisons and cannot exclude all overlapping results.

The catalogue classifies the answer as partial. It leaves open the constants achieved by particular reconstruction algorithms, comparisons for clipped distances, and regimes in which the finite simulation bound fails to vanish.
