# Uniform sampling of larger contract-and-refine neighborhoods

This draft answers `ganapathy2004.1`. It samples exactly uniformly from the noncentral half-RF radius-`p` ball or any selected union of positive spheres about a binary tree. Each output uniquely specifies the lost original split set. Contracted connected components refine independently and commute. A separate proposal for interacting sets chooses a marked adjacent pair and corrects for the number of possible marks.

For fixed `p`, tree preprocessing is linear and sampling a local edit takes expected constant time in the number of leaves. The explicit bound on attempts tends to one as the tree grows at fixed `p`. Creating a full copy of the resulting tree still takes linear time. The bound can grow quickly with `p`.

Read the [paper](docs/paper.pdf), [TeX source](docs/paper.tex), and [research record](docs/RESEARCH.md). Run `python -B checks/verify.py` from this directory for exact small-tree checks. The [submission notes](SUBMISSION.md) describe the draft Lean project and pinned source bundle.

Ganeshkumar Ganapathy, Vijaya Ramachandran and Tandy Warnow posed the question. OpenAI Codex assisted with source review, proof development, the sampler, exact checks and Lean statements under The-Anh Vu-Le's direction.
