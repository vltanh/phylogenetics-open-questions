# Uniform sampling of larger contract-and-refine neighborhoods

The sampler draws uniformly from a positive half-RF ball or any selected union of positive spheres around an unrooted binary tree. Each neighbor determines its lost split set. Separate contraction components refine independently, and a marked adjacent pair proposal corrects for its multiplicity whenever contractions interact.

For fixed radius, preprocessing is linear in the leaf count and sampling a local patch takes expected constant time in that count. The bound on the mean proposal count tends to one at fixed radius. Materializing the resulting tree takes linear time. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

Run `python -B checks/verify.py` for the full-spectrum comparison and `python -B checks/verify_runtime.py` for the exact replay of the sampler's actual choices. [Primary-source comparison](docs/RESEARCH.md) · [Lean scope and archive](SUBMISSION.md)

Ganeshkumar Ganapathy, Vijaya Ramachandran and Tandy Warnow posed the question. The-Anh Vu-Le directed the research.
