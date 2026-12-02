# Sampling the DLCoal posterior for a fixed gene-tree topology

The draft constructs both an independence Metropolis chain and an exact rejection sampler for the DLCoal posterior. Proposals are dated locus histories from the duplication–loss process conditioned on observed per-species locus counts. The chain weights them by the probability of the fixed gene topology under the bounded daughter coalescents. A traceback draws the gene-to-locus mapping so the output includes the reconciliation from Eq. (4a), with a locus-tree marginal obtained by dropping the mapping.

The model uses a fixed dated species tree, supplied rates and population sizes, and complete observed locus counts. It covers the original one-allele-per-locus setup and also a supplied partition of multiple alleles into observed loci. In a synthetic three-copy example the proposal removes an arbitrarily rare count event and accepts at least one third of proposals. Large families may still need exponentially many configurations, and the convergence bound depends on the probability of the topology under the count-conditioned prior.

| Deliverable | Status |
| --- | --- |
| [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex) | Three theorems and a worked example. Independently reviewed. |
| [Executable checks](checks/verify.py) and [recorded outputs](checks/results.json) | 3,625 exact coefficient comparisons, 56 label assignments, 240 exact topology comparisons, 3,840 finite-chain total-variation bounds, and a seeded synthetic bridge check. |
| [Lean draft](lean/DLCoalPosterior/Main.lean) | Nine declaration targets with explicit proof holes. |
| [Standalone Palomar source](submission.zip) and [SHA-256](submission.sha256) | Challenge and Solution drafts, config, metadata, paper and pinned dependencies. |

Run the checks from the package directory.

~~~sh
python checks/verify.py
python checks/build_submission.py --check
sha256sum -c submission.sha256
~~~

The Lean draft states the marked coefficient identity from the raw birth–death generating function and the Yule bridge density. It defines the finite population and lineage-configuration tables, and states the branch path grouping, module normalization, projected traceback mass, continuous measure kernel, total-variation bound, exact rejection and joint posterior formula, and example inequality. The end-to-end construction of dated locus and cut-module measures, stochastic traceback implementation, complexity claims, and Python refinement remain at manuscript level. Lean, Comparator and NanoDa execution were deferred. The Python checks validate component identities on specified instances. They include a toy sampler. General floating-point error control and integration into the DLCoal program remain open.

[Source and related work](docs/SOURCES.md) · [Contributor credit](docs/CREDITS.md)
