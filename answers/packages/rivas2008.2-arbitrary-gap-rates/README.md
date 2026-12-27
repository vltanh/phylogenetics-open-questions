# Arbitrary substitution, deletion and insertion composition

The augmented endpoint law extends Rivas and Eddy's geometric insertion slots to nonstationary birth compositions, state-dependent deletion and arbitrary finite substitution generators. The manuscript characterizes exactly when this endpoint family composes across time. An ordered continuous-time branching process realizes the same instantaneous edit rates throughout the parameter range. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

A finite system on target substrings gives tagged branch probabilities. A fixed traversal of the tree resolves the order of independent insertions. The tree calculation sums retained histories and bounds the probability omitted by limiting root length, maximum word length and proposal counts.

Run `python checks/verify.py` for exact comparisons of substring Taylor coefficients with the tagged word generator. Run `python checks/verify_independent.py` for rational uniformization bounds and tag-support checks in the finite-time critical process. [Numerical and exact checks](checks/) · [Lean scope](docs/FORMALIZATION.md) · [Archive](submission/palomar-submission.tar.gz) · [Checksum](submission/SHA256SUMS)

Elena Rivas and Sean R. Eddy posed the question. Jeffrey Thorne, Hirohisa Kishino and Joseph Felsenstein introduced the immortal-link model. István Miklós, Gerton Lunter and Ian Holmes describe the general rate-grammar setting. The-Anh Vu-Le directed the research. [Original question](https://doi.org/10.1371/journal.pcbi.1000172) · [Rate grammars](https://doi.org/10.1093/molbev/msh043)
