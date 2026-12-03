# From posterior surveys to independent erasure on trees

This package addresses [bhatnagar2011.6](../../../questions/bhatnagar2011.6.json). Nayantara Bhatnagar and Elitza Maneva asked whether finite surveys could be converted into independent noisy boundary experiments and used to certify nonreconstruction arbitrarily close to a threshold below Kesten–Stigum. OpenAI Codex derived the cutset comparison, finite-resolution bound, and exact example. The-Anh Vu-Le directed the research. [Original paper, Section 3.3, p. 866](https://doi.org/10.1137/090751244)

A survey bounds the complementary Doeblin coefficient of the finite descendant experiment. This coefficient is the least retention of a marked erasure channel that can generate it. Conditional on the cutset spins, the descendant experiments factor, so the comparison uses independent erasures. Every nonreconstructible parameter strictly below Kesten–Stigum in the regular stationary setting therefore admits a finite survey certificate. The explicit grid error gives a sufficient resolution after a finite-depth margin is known. At criticality the transfer applies when a positive robust-erasure cutoff is independently established.

- [Paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact check](checks/verify.py). Run `python checks/verify.py` to verify the garbling on correlated cutset spins and the depth-five, seven-point certificate for a binary channel with a zero transition entry.
- [Lean project](lean/) and [Palomar metadata](lean/palomar/ErasureCompleteness/formalization.yaml)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

The eight Lean theorem proofs remain unfinished. The draft gives finite experiment statements for the erasure comparison, grid-error mechanism, and the exact example. The manuscript gives the infinite-tree transfer, rederives the retention estimate used from the related [quadratic certificate draft](https://github.com/vltanh/phylogenetics-open-questions/pull/1356), and states the critical assumptions. Lean elaboration, kernel checking, and Comparator are deferred.
