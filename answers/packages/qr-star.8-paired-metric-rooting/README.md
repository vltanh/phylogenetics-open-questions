# Species-tree rooting by contrasts of paired gene distances

This draft partially answers [qr-star.8](../../../questions/qr-star.8.json). It takes a correct unrooted binary species topology and estimates its root from distances within pairs of unrooted gene trees under the multispecies coalescent. The mutation rates may vary by population and backward time. Any time-dependent locus effect is shared across populations, and taxon-specific pendant offsets may be unknown and fixed across loci.

The paired contrast cancels the unknown height difference, leaving a zero-atom probability equal to the squared rooted gene-triplet probability. The paper gives finite error bounds with noisy distances, a logarithmic-query root locator, and a low-ILS comparison between exact gene metrics and gene topologies. Under this model two exact gene metrics suffice with probability tending to one as ILS vanishes. One metric can give only chance minimax success on three taxa with unbounded unknown pendant offsets. Exact unrooted species substitution lengths alone also give chance minimax success when population rates are unknown. Empirical comparison to QR-STAR remains open.

- [Paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary sources and prior-work audit](docs/SOURCES.md)
- [Lean statements](lean/PairedMetricRooting/Main.lean) and [standalone Palomar source](palomar-paired-metric-rooting.tar.gz)

Run `python checks/verify.py` to enumerate deterministic root queries and check the contrast formulas, bounded perturbations and low-ILS arithmetic. The standalone archive contains a pinned toolchain and Mathlib manifest, Challenge and Solution sources, Comparator configuration and v0.4 metadata. Eleven theorem proof obligations remain unfinished. They concern the algebraic contrast identity, rate preimages, paired atom, MSC gap, distance-error sandwich, ranking, halving, JC correction, common-atom lower bound, three-root prior, and the species substitution metric construction. The stochastic and graph-theoretic steps are identified as manuscript bridges. Lean and Comparator compilation were deferred.

Yasamin Tabatabaee, Sébastien Roch and Tandy Warnow posed the question. Gautam Dasarathy, Elchanan Mossel, Robert Nowak and Sébastien Roch established the conditional distance contrast in the stochastic Farris transform. The-Anh Vu-Le directed this work. OpenAI Codex (GPT-6.2) assisted with the mathematical draft, finite checks and Lean statements.
