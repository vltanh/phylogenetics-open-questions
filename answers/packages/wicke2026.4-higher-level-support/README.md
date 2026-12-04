# Compatible hybrid-clade support on higher-level trees of blobs

This draft addresses [wicke2026.4](../../../questions/wicke2026.4.json). Port-labeled blob templates provide root-invariant hybrid-clade signatures at any level. A weighted product of template choices, conditioned on compatibility with one common root, gives exact component support on the scaffold. The method counts a feasible assignment once even when several roots are possible.

On a common scaffold, one strict-majority predicate per blob extends to a feasible assembly. Two adjacent binary level-2 blobs show that one half is insufficient. The method reports component alternatives without selecting one resolved network.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Reference and tests](code/blob_support.py)
- [Primary-source and repository audit](RESEARCH_NOTE.md)
- [Verification and limits](VERIFICATION.md)
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.sha256)
- [Draft Lean source](lean/BlobSupport/Model.lean) and [Palomar metadata](lean/palomar/BlobSupport/formalization.yaml)

Wicke and coauthors posed the question. The-Anh Vu-Le directed the research. OpenAI Codex drafted the manuscript, executable reference, checks and Lean. Lean and Comparator compilation were deferred. Seven Solution proofs remain unfinished.
