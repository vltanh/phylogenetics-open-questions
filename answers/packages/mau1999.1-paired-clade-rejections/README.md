# Within-clade swaps after rejected clock-tree proposals

Partial answer to [`mau1999.1`](../../../questions/mau1999.1.json). Larget and Simon published a clock-preserving LOCAL replacement for the original proposal and compared per-cycle cost on different data. The draft adds a within-clade time-coordinate swap after some of the original sampler's rejected moves. It preserves the posterior and dominates the original kernel off the diagonal. A reproducible homogeneous HKY85 example gives at least a one-quarter one-step topology switch probability where the original kernel has zero. The cichlid E pseudoclade and improvement per unit time remain unevaluated. [Mau, Newton and Larget (1999), §§5, 7 and 9](https://doi.org/10.1111/j.0006-341X.1999.00001.x) · [Larget and Simon (1999), pp. 752–756](https://pages.stat.wisc.edu/~larget/phylogeny/larget-simon-MBE-1999.pdf).

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Lean scope and unfinished proofs](LEAN.md)
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

The-Anh Vu-Le directed the research and maintains the package. OpenAI Codex developed the application and example and drafted the manuscript and Lean source. Credit for delayed rejection and the off-diagonal variance theorem belongs to their cited authors.
