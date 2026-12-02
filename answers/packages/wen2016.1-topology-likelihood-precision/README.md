# Precision limits for gene-tree likelihoods under the network coalescent

Draft partial answer to [wen2016.1](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/wen2016.1.json). On binary networks with fair independent inheritance, the gene-tree topology law is within an explicit additive total variation bound of the distribution of uniform network switchings. Integer edge lengths give a polynomial-time reduction from Tree Containment to relative likelihood evaluation within one quarter. The same reduction works for a binary-specified absolute tolerance. Direct simulation gives an additive sampling bound and a relative guarantee with a known positive mass bound.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Question and prior work](docs/SOURCES.md)
- [Exact finite likelihood checks](checks/verify.py)
- [Lean model](lean/NetworkPrecision/Core.lean), [theorem targets](lean/palomar/NetworkPrecision/Challenge.lean) and [scope](LEAN.md)
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

Run the likelihood checks with Python from the package directory. They compare 63 topology masses for three binary network examples at three length settings each. The exact rational recursion computes the MSNC law from the Kingman lineage-count transition and uniform pair indices, independently of the switching recursion. It also checks the numerical gaps and nearest-integer recovery of the switching counts. A separate Codex agent reviewed the independence and coupling argument, the subdivision equivalence, the hardness gap and the sampling bounds.

Wen, Yu and Nakhleh posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the coupling and hardness reduction and prepared the manuscript, checks and Lean draft.
