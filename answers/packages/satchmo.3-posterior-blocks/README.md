# Posterior confidence for blocks in a SATCHMO merge

Partial draft for [satchmo.3](../../../questions/satchmo.3.json). Hold the child alignments, the two profile roles and one displayed route fixed. The proposed mask uses the posterior probability of jointly visiting all displayed matches in each retained block. Forward and backward sums and paths between consecutive anchors provide constant-time interval queries after grid-size preprocessing. A dynamic program chooses a maximum-weight separated-block mask with a prescribed simultaneous guarantee under the fixed route law. Actual structural superposability and calibration of the entire progressive procedure remain open.

- [Paper source](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Question and prior-work audit](RESEARCH.md)
- [Exact route and mask checks](checks/verify.py), run with `python3 checks/verify.py`
- [Draft Lean statements](lean/ProfileBlocks/Main.lean) and [Lean notes](lean/README.md)
- [Standalone Palomar source archive](palomar-source.zip) and [SHA-256 checksum](palomar-source.zip.sha256)

Robert C. Edgar and Kimmen Sjölander posed the question. The-Anh Vu-Le directed this research. OpenAI Codex developed the algorithm, proofs, checks, draft Lean statements and Palomar files.
