# A local gene-order likelihood for PrIME-GSR

This draft extends the PrIME-GSR model with finite signed local gene-order states. Inversions evolve the state along a copy lineage. At a duplication one copy inherits the state and the other draws a new context from a stationary distribution. Duplications that disappear from the reconstructed gene tree still affect the surviving copy's context. Their contribution has a closed form in terms of GSR's original scalar one-lineage propagator.

The marked time-grid recursion uses the original GSR weights and legal mappings. Summing over all order observations recovers the original sequence-based model. The reference implementation takes finite reconciliation-grid weights as input. It supports one focal gene family with a fixed local marker set and does not supply a native PrIME-GSR or PrIME-DLRS patch.

- [Draft manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary source audit](SOURCE_AUDIT.md)
- [Branch kernels and grid recurrence](checks/solve.py), with [verification](checks/verify.py)
- [Lean types and definitions](lean/GsrSynteny/Defs.lean) and [eight draft theorem statements](lean/GsrSynteny/Main.lean)
- [Standalone Palomar source package](submission/palomar-submission.tar.gz) and [SHA-256 digest](submission/SHA256SUMS)

Run `python checks/verify.py` in the package directory. The checks use Python's standard library. The grid fixture supplies original scalar weights explicitly and compares all marked tip patterns with direct enumeration of placements and hidden states.

Lean `v4.37.0-rc1`, Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and all transitive revisions are pinned. All eight Lean proofs are explicitly unfinished. Lean compilation and Comparator were deferred. The branching-process derivation, differential uniqueness and the global coupling estimate are given in prose.

Örjan Åkerborg, Bengt Sennblad, Lars Arvestad and Jens Lagergren developed GSR and formulated the question. The-Anh Vu-Le directed the catalogue research. OpenAI Codex derived the model extension and drafted the manuscript, checks and Lean targets.
