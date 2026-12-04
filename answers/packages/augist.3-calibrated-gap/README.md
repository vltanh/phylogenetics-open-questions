# Calibrating constrained deep-coalescence gaps

Draft answer for [augist.3](../../../questions/augist.3.json). The paper computes the exact paired gap distribution from fixed saved genealogy banks. It gives a whole-bank permutation test for a fixed rooted triple using an unknown monotone, label-equivariant reporting law. For general finite constraints it gives a rational polynomial null tail and a certified bound over branch lengths when the finite bank observation channel is known.

The source proposal is Jeffrey C. Oliver's AUGIST §3, p. 2933. The calibrated tests require independent loci and exact constrained and unrestricted scores. Neither guarantee establishes the sampling law of arbitrary saved Bayesian genealogy chains. [Research and source audit](docs/RESEARCH.md)

- [Draft paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Paired gap and permutation code](src/gap.py) and [Kingman null code](src/msc.py)
- [Exact arithmetic checks](checks/verify.py)
- [Lean and Palomar submission notes](SUBMISSION.md)
- [Standalone source package](submission.zip), [checksum](submission.zip.sha256), and [manifest](MANIFEST.json)

Run `python -B checks/verify.py` from the package directory with Python 3.10 or later. The prototypes and checks use only the standard library. Lean and Comparator remain deferred.

The-Anh Vu-Le directed this work. OpenAI Codex assisted with the literature audit, proofs, prototype, synthetic checks and Lean statement draft.
