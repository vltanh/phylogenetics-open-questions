# Which selected subnetworks identify a rooted network?

This draft addresses [dimple.1](../../../questions/dimple.1.json). Taxon-triple coverage is necessary and sufficient for uniform identifiability of recoverable binary level-at-most-two or binary tree-child networks from exact standard rooted restrictions and a true tree of blobs. The necessity proof uses two simple galls with the same guide and identical restrictions whenever one prescribed triple is absent. For a simple gall with known hybrid port, only triples through that port are uniformly required.

The draft gives a deterministic raw first-fit schedule using a number of disjoint-subset runs of order $O((n/s)^2)$, a matching lower bound, exact random coverage probabilities and a hard weighted-item capacity obstruction.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Reference and coverage schedule](code/gall_coverage.py)
- [Original paper, code audit and prior literature](RESEARCH_NOTE.md)
- [Verification and scope](VERIFICATION.md)
- [Standalone Palomar source](palomar-source.zip) and [checksum](palomar-source.sha256)
- [Draft Lean model](lean/GallCoverage/Model.lean) and [Palomar metadata](lean/palomar/GallCoverage/formalization.yaml)

Guang and coauthors posed the question. The-Anh Vu-Le directed this work. OpenAI Codex drafted the paper, proof, reference, checks and Lean. The gall coverage equivalences and the partition and schedule bounds have proof placeholders.
