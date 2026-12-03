# Local MCMC for the long-indel alignment posterior

Draft resolution of `miklos2004.3`. The fixed-tree sampler updates one ancestral word and its incident branch trajectories. It admits overlapping indels and uses the original integrated trajectory weight without truncating event count or length. The bridge proposal has two terms, and summing out the proposed center letters costs one finite sum per site. The PDF states the posterior, detailed-balance proof, support conditions, and positive trajectory series.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Reference sampler](checks/sampler.py) and [verification script](checks/verify.py)
- [Lean theorem statements](lean/TrajectoryMCMC/Results.lean) and [Palomar source](submission/palomar-submission.tar.gz)

Run integrity checks with `PYTHONDONTWRITEBYTECODE=1 python3 checks/verify.py` from this directory. The code uses Python 3.10 or newer and the standard library. The sampler accepts positive rational stationary transition matrices for fixed branches. It returns posterior states and partitions of leaf residues into homologous alignment columns. It has no mixing guarantee.

Seven Lean proofs are unfinished. The theorem statements are draft targets and their compilation has been deferred. The manuscript also proves the conservativity argument, projection to alignment classes and the almost-sure numerical stopping criterion in prose. Lean statements refer to the actual marked path distribution and local transition kernel. The standalone archive has pins for Lean and Mathlib and an archive checksum.

Miklós, Lunter and Holmes supplied the question and model. The-Anh Vu-Le directed the catalogue work. OpenAI Codex developed the draft and its checks.
