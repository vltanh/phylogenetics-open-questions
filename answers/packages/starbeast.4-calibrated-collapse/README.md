# Pairwise species evidence in a collapse-tree coalescent analysis

A phylogenetic analysis with singleton input tips can estimate a species partition, its block count and the species tree jointly. A probability law on partitions can encode coherent morphology and geography judgments. The collapse prior contributes its own partition probabilities, which enter the denominator of the correction. [Heled and Drummond (2010), p. 579](https://doi.org/10.1093/molbev/msp274).

For a uniform tip order with independent heights, a partition $P$ of $n$ tips into $k$ blocks has mass $k! \prod_{B\in P}|B|! \,q^{n-k}(1-q)^{k-1}/n!$, where $q$ is the chance that a height is at or below the cutoff conditional on the hyperparameters. The formula follows from the published labelled partition probability conditional on block count and the binomial distribution of the number of gaps above the cutoff. The mixture probability $q$ includes both the collapse component and the ordinary birth–death heights below the cutoff. [DISSECT, §2.1, Fig. 2 and Supplement §9](https://doi.org/10.1093/bioinformatics/btu770).

With full support on partitions at every hyperparameter value, the ratio of a supplied partition probability to the induced mass replaces the partition law and preserves the conditional coalescent state and the hyperprior. If the origin distribution admits origins below the cutoff, the formula uses a support-compatible hyperprior. The proper posterior uses a measurable likelihood with positive, finite evidence.

The model takes a coherent law on partitions as input. Jones's technical note constructs a prior from elicited pairs by summing weights over spanning trees, with resulting marginals that can differ from the elicited probabilities. Exactly calibrated forest priors are one possible input. [Jones (2016), §2](https://www.indriid.com/2016/2016-04-18-priors-pairs.pdf). [Calibrated forest prior draft](https://github.com/vltanh/phylogenetics-open-questions/tree/main/answers/packages/jones2014.3-calibrated-forest-priors).

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex).
- Run `python checks/verify.py` for the exact reference checks and `python checks/independent.py` for the partition and calibration audit.
- See [proof scope](docs/paper_routes.tsv) and [the Lean project](lean/CollapsePrior/Main.lean).
- [Standalone source archive](submission/source.zip) and [replay instructions](submission/README.md).
