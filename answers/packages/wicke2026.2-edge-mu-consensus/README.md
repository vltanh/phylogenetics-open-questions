# An exact rooted edge-μ median on a fixed tree of blobs

This draft addresses [wicke2026.2](../../../questions/wicke2026.2.json). It minimizes the weighted sum of rooted edge-μ distances over all simple cycle expansions of a fixed rooted tree of blobs with predetermined hybrid exits. Input networks may have other scaffolds and hybrid exits.

The entry-to-leaf path vectors are invariant across candidate orders. This allows a subset dynamic program for each blob and an exact compositional optimum. Two nested four-cycles exhibit an interaction when an inner hybrid exit changes.

- [Draft paper in PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact reference implementation](code/edge_mu.py)
- [Source and prior-work audit](RESEARCH_NOTE.md)
- [Verification and limitations](VERIFICATION.md)
- [Standalone Palomar source archive](palomar-source.zip) and [SHA-256](palomar-source.sha256)
- [Draft Lean model](lean/EdgeMuConsensus/Model.lean) and [Palomar metadata](lean/palomar/EdgeMuConsensus/formalization.yaml)

Kristina Wicke and coauthors posed the question. The-Anh Vu-Le directed the research. OpenAI Codex drafted the proof, reference, checks and Lean source. Lean and Comparator compilation are deferred and seven Solution proofs remain unfinished.
