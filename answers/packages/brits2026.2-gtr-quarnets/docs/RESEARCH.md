# Sources and scope

The [catalogue question](../../../../questions/brits2026.2.json) comes from [Brits, Holtgrefe, van Iersel and Martin, arXiv version 3](https://arxiv.org/abs/2607.12919v3). In Section 6 on page 24 the GTR question follows the level-one result. Section 2 defines the semi-directed graph and the independent mixture of displayed trees. Theorem 4.9 identifies level-one topologies on the restricted JC, K2P and K3P parameter domains up to reticulation placement in triangles.

The stationary common-generator extension uses positive branch lengths and interior parental probabilities. A comparison network chooses its own generator. Shared observable pair operators imply a common eigenbasis through strict decrease of path attenuation as a function of the decay rate. This handles repeated rates and branches collapsed by restriction. A path mixture need not itself be an exponential of the same generator at a single time.

With commuting edge-specific channels, rotations of joint eigenspaces of the observed pairs can mix distinct edge eigenvalues. The proof compares the observable tests in the two bases directly. The [rotation example](../checks/rotation.py) has scalar nonconstant spectra at every pair and a nonscalar parent edge.

The cut oracle uses the four-leaf tensor even when the pair products are identical in each spectral mode. A crossed cut would force normalized cyclic symmetry on the adjacent triangle tensors. Repeated-mode products then contradict the two port inequalities. For bases with vanishing repeated coefficients the strict product bound and the diagonal fourth moment exclude the crossed identity.

## Related results

* [Frohn et al., Theorem 14](https://arxiv.org/abs/2409.06034) gives reconstruction from quarnet splits and oriented four-cycles, with the triangle ambiguity described in part (b). Step 2 of the proof uses a trinet across three sectors. The [published version](https://doi.org/10.1016/j.jcss.2025.103655) gives the query algorithm. The sector argument in this package derives the incidence isomorphism directly.
* [Gross et al.](https://doi.org/10.1007/s00285-021-01653-8) address generic network identification in group-based models. [Allman, Baños and Rhodes](https://doi.org/10.1007/s00285-022-01734-2) treat species networks under a coalescent and logDet distances. Their sampling models and topology assumptions matter when comparing claims.
* [Casanellas and Steel](https://doi.org/10.1007/s00285-016-1055-8) describe the independent-cluster representation of equal-input mixtures. In the F81 double-triangle fixture, equality-pattern inversion gives an independent check of the cut by its positive two-block partition mass.
* [Kriebel](https://doi.org/10.5281/zenodo.22136869) gives a Kimura tree and theta collision. The F81 example here compares a triangle with a theta using one common generator. It applies at arbitrary positive stationary frequencies and is compatible with JC tree separation because the triangle itself contains a cycle.

The model excludes zero-length original edges, boundary inheritance weights and edge-specific noncommuting rate families. The population theorem leaves finite-data performance and inference of triangle directions outside its scope.
