# Distance-only recovery of a deep quartet in random phylogenies

This partial answer to `roch2010.2` infers the quartet connecting four known Galton–Watson clades. The estimator uses their exact cross-clade Hamming counts. Its sample bound is uniform in the four clade depths under a mean-correlation condition, even when edge lengths are unbounded. A long cutset shows why an unrestricted global arithmetic average is insufficient.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Quartet rule](checks/quartet.py) and [exact checks](checks/verify.py), run with `python checks/verify.py`
- [Standalone Palomar source](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Exact replays checked 746 clade environments, 768 expected quartet Hamming matrices and 24 cutset bounds. The Lean project pins Lean 4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Five proof bodies remain unfinished. The draft states the environment recurrences, a lower tail bound, deterministic product stability, probability transfer given conditional moment control, and the common-mixture lower-bound step. The manuscript supplies the evolutionary-model calculations used in the transfer. Lean and Comparator were deferred.

Sébastien Roch posed the question. The-Anh Vu-Le directed the research. OpenAI Codex derived the analysis and prepared the drafts.
