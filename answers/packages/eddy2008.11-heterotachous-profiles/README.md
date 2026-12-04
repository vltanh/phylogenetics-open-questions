# A heterotachous homolog profile with sharp search thresholds

This package advances [eddy2008.11](../../../questions/eddy2008.11.json).
It studies a two-block binary profile in which a branch-level regime
assigns the slow and fast rates in opposite orders. The homolog model
and pooled independent profile have identical single-position marginals.
A sharp retrieval threshold shows when preserving the regime permits
reliable identification and when total match counts are insufficient.
The rates can be estimated on a closer branch and extrapolated to a
known larger distance.

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](RESEARCH_NOTE.md), [code](code/model.py), and
  [verification record](VERIFICATION.md)
- [Pinned Palomar source archive](palomar-source.zip) and
  [checksum](palomar-source.sha256)

Run the synthetic checks with Python 3.10 or later.

    python -B checks/verify.py

The performance theorems apply to an ungapped binary profile, a known
site partition, and independent candidate windows. Gapped protein
profiles and empirical evaluation remain open. The draft Lean has
seven unfinished proofs. Lean and Comparator execution are deferred.

Sean R. Eddy posed the question. The-Anh Vu-Le directed the work,
and OpenAI Codex developed the proofs, implementation, checks, and
draft formalization.
