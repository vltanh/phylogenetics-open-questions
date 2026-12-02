# A founder-conditioned ancestral recombination graph on a locus tree

For `rasmussen2012.3`, the draft keeps the DLCoal birth–death law and replaces the gene tree with an ancestral recombination graph on finitely many ordered sites. Each daughter component is conditioned on one ancestral chromosome at its duplication. A finite-state bridge with event traceback samples the graph and gives a bound on the error from truncating virtual events. At zero crossover rates the construction is DLCoal. A two-site example shows how the single-chromosome condition changes a marginal coalescence-time distribution.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior work](docs/SOURCES.md)
- [Exact rational checks](checks/verify.py) run with `python3 checks/verify.py`
- [Lean target map](LEAN.md)
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

The model is for a finite dated locus history with positive daughter stems, piecewise constant rates, and matching site coordinates. State enumeration is combinatorial in the size of the sample and locus. Scalable posterior inference on unknown locus histories remains open here. The draft Lean declarations are pinned and uncompiled, with eight explicit proof holes.

Matthew D. Rasmussen and Manolis Kellis formulated the original question. The-Anh Vu-Le directed this work. OpenAI Codex developed the construction and drafted the paper and checks.
