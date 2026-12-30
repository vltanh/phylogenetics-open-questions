# Same-site phylogeny reconstruction near a branch-length grid

This package advances `daskalakis2011.1`. The original rounded algorithm still recovers the topology from logarithmically many sites when arbitrary real CFN branch lengths are within a sufficiently small total squared deviation of a grid assignment. The comparator has the same topology and is used only in the analysis. The algorithm uses the same sites throughout. The result also applies to the original Jukes–Cantor corollary within its stated branch bound. A synthetic CFN cherry calculation illustrates the distinction between a fixed and a selected comparison. Unrestricted continuous lengths and the unrounded algorithm remain open here.

- [Manuscript](docs/paper.tex) and [PDF](docs/paper.pdf).
- Run `python checks/verify.py` to reproduce the exact Bernoulli and categorical second moments and selected-cherry probabilities. Run `python checks/check_statements.py` to check synchronization with the independent Palomar statements.
- The [theorem map](docs/theorem-map.tsv) gives six draft Lean targets. The draft models the shared finite conditional failure probability, assumes the input guarantee for the grid model, and states the quantitative transfer. The manuscript supplies the mapping from latent CFN or JC increments to the observed leaves, the original algorithm and its parameter choice, and the CFN realization of the selected-cherry example.
- [Standalone Palomar source](palomar-source.zip) includes the pinned Lean project, Challenge, Solution, Comparator configuration, metadata, and file hashes. The six library proofs are unfinished. The six Challenge holes are intentional. Lean and Comparator compilation are deferred.

Constantinos Daskalakis, Elchanan Mossel, and Sébastien Roch posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the arguments, source comparison, exact checks, and Lean draft. A separate Codex agent reviewed the proofs.
