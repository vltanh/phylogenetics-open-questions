# Sampling phylogenetic parameter links across data blocks

[Paper (PDF)](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone source](submission/source.tar.gz)

Each parameter family has its own partition of prespecified data blocks. The prior-conditional move reassigns one block, can create or remove a group, and uses that block's likelihood ratio. A fixed mixture of posterior-invariant moves with a full-prior refresh gives a uniform convergence bound when the likelihood is bounded and its prior mean is positive.

For product partition weights, a ranked subset transform computes the exact conditional normalizers in $O(n^2 2^n)$ arithmetic operations after computing the group integrals. These normalizers give conditional partition draws and co-assignment probabilities. Within-group posterior draws require their own exact conditional sampler.

[Huelsenbeck, Larget and Alfaro](https://doi.org/10.1093/molbev/msh123) pose joint model averaging across data partitions. [Neal](https://doi.org/10.1080/10618600.2000.10474879) gives prior-conditional allocation for Dirichlet-process mixtures. [Wu, Suchard and Drummond](https://doi.org/10.1093/molbev/mss258) use site-level allocations. [Moore et al.](https://arxiv.org/abs/1409.0906v1) describe Dirichlet-process linking on prespecified data subsets in AutoParts.

Run `python checks/verify.py` and `python checks/verify_independent.py` for exact finite arithmetic checks. From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. The theorem map gives the formal scope. [Credits and theorem map](docs/CREDITS.md)
