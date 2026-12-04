# Finite edge-colour block model identification

This draft answers `allman2009-identifiability.4`. It transfers the source's binary Kruskal rank argument by coarsening, and gives generic identification of any fixed number of groups from the exact coloured graph law on (2d+2) vertices when the degree-(d) colour monomials have sufficient dimension. The joint star-moment algorithm recovers a single labeling even when group weights coincide, or no individual colour separates all groups.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Recovery algorithm](checks/recover.py) and [exact replay](checks/verify.py), with [pinned Python dependency](checks/requirements.txt)
- [Standalone Palomar source](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

The executable checks recover 13 rational models, compare 324 exact event probabilities against direct enumeration, and check 1,024 entries in a clique coarsening. The Lean package pins Lean 4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Six draft proofs remain unfinished. Lean compilation and Comparator were deferred.

Elizabeth S. Allman, Catherine Matias and John A. Rhodes posed the question. The-Anh Vu-Le directed the investigation. OpenAI Codex developed the star inversion and drafts.
