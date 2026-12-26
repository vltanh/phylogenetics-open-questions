# Shared environmental responses and identification of Brownian phylogenies

For `cavallisforza1967.2`, shared random environmental responses can correlate changes on distinct branches of the Gaussian model. Under a common Ornstein–Uhlenbeck pull, the conditional mean difference between lineages with the same optimum decays exponentially.

The covariance gives linear feasibility tests for a candidate clock topology and for ambiguity between a pair of specified topologies. Diagonal contrasts identify the tree, its effective lengths, and the environmental covariance under a kernel condition met by every nonnegative single exposure. Distinct positive-length quartet topologies can share the exact Gaussian law with a common supplied exposure design and prescribed height.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact rational checker](checks/verify.py) and [results](checks/results.json)
- [Lean scope and verification](LEAN.md)
- [Standalone Lean archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

Run `python checks/verify.py` for the synthetic covariance recovery and quartet checks. Cavalli-Sforza and Edwards posed the question and supplied the baseline model. The-Anh Vu-Le directed the catalogue research.
