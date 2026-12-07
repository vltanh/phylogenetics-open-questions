# Fixed-locus inconsistency of MP-EST with a known outgroup

For every positive length bound, one four-species model makes the exact ASTRAL, NJst and known-outgroup MP-EST objectives converge to an incorrect relationship under per-locus CFN likelihood with uniform ties. It works across deterministic mixtures of lengths up to the bound. The manuscript gives a sharp error tolerance in terms of the true quartet margin. The catalogue question is [chou2015.4](../../../questions/chou2015.4.json).

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Sources and mathematical review](docs/SOURCES.md)
- [Lean proofs](lean/ShortLocusSummary), [Comparator](lean/palomar/ShortLocusSummary/comparator.json) and [formalization metadata](lean/palomar/ShortLocusSummary/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Lean proves the modal equivalence of ASTRAL, NJst and both MP-EST objectives, the CFN law under subdivision of the outgroup edge, the uniform tie law, the total-variation transfer to mixed length schedules, the finite-sample probability bound and its eventual-mode consequence, and the sharp recovery margin. The fixed-tree ML bias and existence and approximation of the matching coalescent law are treated in the manuscript.

Run `python3 checks/verify.py` and `python3 checks/independent.py` at the package root. Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`.

Chou and coauthors posed the question. Roch, Nute and Warnow proved the underlying CFN bias and unrooted inconsistency. Liu and coauthors supplied the MP-EST and NJst objectives. The-Anh Vu-Le directed the work. OpenAI Codex developed the rooted and varying-length extensions and contributed the manuscript and Lean proofs.
