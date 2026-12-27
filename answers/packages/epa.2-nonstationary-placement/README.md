# Nonstationary short-read placement with quartet confidence sets

Berger, Krompass and Stamatakis asked how to place reads when unrelated taxa independently acquire the same composition. For a correct reference topology and supplied homologous columns, the draft uses the existing paralinear quartet test and edge-centroid navigation. A deterministic path bound gives a confidence set for the true edge under positive invertible general Markov transitions. The bound allows composition to vary by lineage and through site-specific root distributions with shared transitions, and allows up to a supplied number of arbitrarily corrupted columns.

A three-leaf reference example gives a pair of different attachments with identical reference distributions. Their full read laws can be arbitrarily close at any fixed read length. The confidence procedure can return a region when the read supplies too little evidence. The coverage is per read and can be conservative.

- [Draft paper in PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Pinned Lean and proof scope](LEAN.md)
- [Standalone Palomar archive](palomar-source.zip) and [SHA-256 checksum](palomar-source.zip.sha256)

The dependency-free reference implementation takes a fixed unrooted binary tree with integer vertex labels and an alignment on a common, fully observed column mask. Call build_index with the list of reference edges. Then call place with the index, the read's sequence, a mapping from reference leaf labels to their corresponding sequences, and alphabet size k. Each letter is an integer from zero through k−1. The result is a confidence subtree whose edges can be enumerated with its edges() method. The optional greedy flag forces a single edge. The implementation uses an upward rational approximation to the manuscript's bound and exact rational determinant arithmetic. Prespecified classes are covered by the paper; this code handles a single class.

Run python3 checks/verify.py to check the exact examples, determinant perturbations, every placement path through seven reference leaves, and both certification and abstention. Empirical read placement performance and joint read-to-reference alignment were not tested.

The-Anh Vu-Le directed the research. OpenAI Codex developed and reviewed the draft arguments and checks. The original question is credited to Simon A. Berger, Denis Krompass and Alexandros Stamatakis.
