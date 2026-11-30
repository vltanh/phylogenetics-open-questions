# Literature and repository exclusion audit

Checked 29 November 2026. Question: `rhodes2020.8`, exact family **Quartet inference**, theoretical.

## Original source and published neighboring work

1. **Rhodes (2020), Topological metrizations of trees, and new quartet methods of tree inference.** [DOI](https://doi.org/10.1109/TCBB.2019.2917204), [author manuscript](https://pmc.ncbi.nlm.nih.gov/articles/PMC7650847/). Algorithm 1 uses `D(x,y)=2q(x,y)+2N−4`. Section 6 discusses QDS and its distance-method dependence; Section 8 motivates comparison with maximum quartet consistency. The paper proves exact recovery on error-free complete compatible input and QDC consistency under stated models. Those published results are credited, not presented as new.
2. **Yourdkhani–Rhodes (2020), Inferring Metric Trees from Weighted Quartets via an Intertaxon Distance.** [DOI](https://doi.org/10.1007/s11538-020-00773-4), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC7654726/). Its weights are internal quartet branch lengths, distinct from our complete unweighted quartet inputs and from generic confidence weighting. It does not establish MQC sufficiency of the QDS distance table.
3. **Snir–Rao (2010), Quartets MaxCut: A Divide and Conquer Quartets Algorithm.** [DOI](https://doi.org/10.1109/TCBB.2008.133), [primary author material](https://math.haifa.ac.il/raphy/papers/quartets.pdf). Quartet graphs retain same-side and cross-side edge counts, an adjacent aggregation. QMC recursively continues to use quartet information; it is not generally a decoder of only the original single QDS matrix. Our theorem must not be misreported as a universal QMC lower bound.
4. **MSCquartets documentation.** [QDS](https://search.r-project.org/CRAN/refmans/MSCquartets/help/QDS.html), [quartetDist](https://search.r-project.org/CRAN/refmans/MSCquartets/html/quartetDist.html). The implementation documents the distance construction and selectable tree-fitting method separately, consistent with the observation model here.

Targeted searches included “Quartet Distance Supertree maximum quartet comparison”, “QDS quartet counterexample”, “quartet graph same inconsistent”, “quartet distance information loss tree reconstruction”, and “quartet maxcut same graph”. No matching constant-summary MQC-decision obstruction or sharp five-taxon fiber statement was found. This is a bounded search result, not proof of historical novelty. Published exact-recovery results on compatible input do not answer the adversarial inconsistent-input question addressed here.

## Repository history and exclusions

The audit covered the cloned main branch, all **308** remote refs in the audit snapshot, and all **286** PR titles/bodies then present. No prior directory, exact question-ID content, history or PR claim for `rhodes2020.8` was found. Main at the initial snapshot was commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

Relevant near neighbors were read before proceeding:

- `origin/research/species-tree-round2-20261129:rhodes2020.3-confidence-qds-rigidity`: nonconstant confidence weights can destroy additivity and force an incorrect NJ merge even when all supplied quartet topologies are correct. Its inputs and theorem differ from same-summary ambiguity among complete **unweighted** inconsistent inputs.
- [PR #255](https://github.com/vltanh/phylogenetics-open-questions/pull/255), branch `research/wqmc-metric-rigidity-20261129`, directory `wqmc.3-weighted-fit`: ambiguity and rigidity of positive edge lengths under the normalized metric observation `2I/(P+2I)`. The topology remains fixed there; this draft concerns different optimizing topologies after a different aggregation.
- `chor2001.3-quartet-above-average`, `chor2001.3-quartet-caterpillar-certificates`, and `gramm2003-consensus.13-complete-quartet-above-average` concern parameterized above-average agreement and different projection/kernel bounds. They do not contain the present QDS decision obstruction.

An initial audit of the older candidate `willson1999.1` was abandoned because it had already been explicitly parked as answered in repository history. Published logarithmic-query insertion/reconstruction results were confirmed (Wu–Kao–Lin–You 2008 and Brodal–Fagerberg–Pedersen–Östlin 2001), but no duplicate directory was created for that question.

## Claim discipline

The finite obstruction and its general sparse consequence are proposed original results. The main catalogue question is **Partial**, because worst-case optimization sufficiency is only one part of the intended statistical and practical comparison. No literature result is relabeled as a new theorem, and no claim of completed Lean or Palomar verification is made.
