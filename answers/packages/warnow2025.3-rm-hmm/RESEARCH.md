# Sources and scope

[Warnow, Tabatabaee and Evans, Section 6, p. 25](https://doi.org/10.1089/cmb.2024.0710) ask for consistent methods based on the identifiability papers discussed there. The [manuscript](docs/paper.pdf) distinguishes the sampling assumptions and recoverable topology in each case.

## Ordered sites

[Francis and Moulton](https://doi.org/10.1016/j.jtbi.2018.03.011) use a binary choice at each reticulation. Theorems 3.3 and 3.5 concern unsuppressed spanning trees. Their Section 6 compares networks at equal reticulation count using suitable small switching probabilities. [Alexandrovich, Holzmann and Leister](https://doi.org/10.1093/biomet/asw001) give general hidden Markov identification results for distinct emissions. The proof here uses the finite span of conditional word probabilities to identify emission classes and then proves distinctness by leaf distances. Independent choices at each transition, ordered observations, the tree-child condition and the root restriction are part of this guarantee. The finite grid uses the full word alphabet and may be expensive.

## Independent loci

[Allman, Baños and Rhodes](https://doi.org/10.1007/s00285-022-01734-2) specify the mixture of coalescent mixtures in Section 2. Propositions 3 to 5 give the population distance comparisons, Proposition 1 identifies the rooted quotient from the induced triples and Proposition 9 illustrates why an untied cherry entry can lie on either side of the tie. Theorem 1 names the target. The determinant proof uses a common population marginal and treats the generic triple exclusions explicitly. Dependence within each bounded locus is unrestricted subject to the pooled mean condition. [Frohn et al.](https://doi.org/10.1007/s00026-026-00830-0) give sequence length bounds for a different CFN estimator. Related catalogue discussions include [NANUQ](https://github.com/vltanh/phylogenetics-open-questions/pull/1207) and [neighbor joining](https://github.com/vltanh/phylogenetics-open-questions/pull/556).

## Site patterns

[Gross et al.](https://doi.org/10.1007/s00285-021-01653-8) parameterize the stochastic network models in Section 2. Their Theorem 2 fixes the constraint family and reticulation count. Lemma 8 in Section 5 gives the direction of variety noncontainment that justifies an ascending count search. Pair marginals with base order A, G, C, T distinguish the nested matrix families generically. The ordering in the manuscript first tests simpler families across all counts. Exceptional points can remain indistinguishable under the general stochastic constraints.

[Brits et al., Theorem 4.9](https://arxiv.org/abs/2607.12919v3) give a separate preprint result for the restricted parameter space in Section 2. The corresponding application enforces stochasticity, nontrivial Fourier eigenvalues strictly between zero and one and interior mixing. It groups topologies by triangle placement and makes no genericity exclusion.

## Average distances

[Xu and Ané](https://doi.org/10.1007/s00285-022-01847-8) use blobs defined by edge connectivity. Proposition 14 gives the expectation of a path length in a random displayed tree. Definitions 9 and 17 specify zipping and the split representation, Theorem 12 identifies the resulting mixed network, and Corollary 13 gives the stronger target on its restricted class. Here the samples are path lengths from independent displayed trees or readings with the stated accuracy. An unweighted displayed topology alone need not supply these lengths. [Calibration when topology is known](https://arxiv.org/abs/2407.19343) concerns edge lengths.

## Statistical transfer

[Basu, Theorem 2.1 and Section 2](https://arxiv.org/abs/1409.1534) describe real quantifier elimination. For fixed taxa, eliminating the numerical parameters leaves a finite list of polynomial tests for each candidate. The algorithm guards equality tests against sampling error. Its probability argument uses [Hoeffding's inequality](https://doi.org/10.1080/01621459.1963.10500830). The sample threshold and precisions are independent of unknown bounds and population gaps. Identification in the cited models, feasibility formulas for their images and quantifier elimination enter the paper's application of the Lean sign theorem.
