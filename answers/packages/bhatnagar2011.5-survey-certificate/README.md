# A finite survey certificate for tree nonreconstruction

This package addresses [bhatnagar2011.5](../../../questions/bhatnagar2011.5.json). Nayantara Bhatnagar and Elitza Maneva ask for a general way to turn a finite survey bound into a proof of tree nonreconstruction. OpenAI Codex derived the quadratic inequality and survey certificate and prepared the draft formalization. The-Anh Vu-Le directed the research. [Original paper, Section 3.3, p. 866](https://doi.org/10.1137/090751244)

The certificate applies to bounded-offspring finite-type broadcasts with compatible positive priors. It allows zero channel entries, nonuniform priors, and nonreversible channels. A finite survey bound proves nonreconstruction once it enters a contracting polynomial box. If linear covariance propagation is strictly stable, refining the depth and rational grid eventually certifies every nonreconstructible model in the class. Critical models and general random MRFs with environment-dependent priors beyond the type specification remain open.

- [Paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact checks](checks/verify.py). Run `python checks/verify.py` to check the depth-four certificate for an asymmetric binary channel on a nine-point grid. The checker also implements rational barycentric simplex rounding and exact finite posterior updates.
- [Lean project](lean/) and [Palomar metadata](lean/palomar/SurveyCertificate/formalization.yaml)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

The eight Lean theorem proofs remain unfinished. The proof targets give the finite information bounds, polynomial implications, and worked example. The manuscript supplies the matrix construction, the grid-convergence proof, and the probabilistic interpretation of the inputs to the polynomial bounds. Elaborating Lean and running Comparator are deferred.
