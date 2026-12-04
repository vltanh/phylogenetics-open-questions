# Certified alternate super-quartet trees

Catalogue question `wang2007-global.2` asks for an ambiguity mechanism for
super-quartet merging. A single linear program tests an entire merge prefix
under positive likelihood boxes. Enumerating feasible prefixes yields every
output compatible with those boxes and can certify a unique output. One
synthetic example needs comparison constraints from multiple steps. A second
exhaustively checks all 15 complete five-leaf topologies on a finite likelihood
grid and shows how an alternate branch recovers the best one.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and statement audit](docs/statement-map.md)
- [Exact small-instance checker](checks/verify.py)
- [Draft Lean definitions and statements](lean/SuperquartetAmbiguity/Main.lean)
- [Palomar v0.4 metadata](lean/palomar/SuperquartetAmbiguity/formalization.yaml)
- [Standalone sources](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Run `python3 checks/verify.py` from this directory. The reference search uses
Fourier–Motzkin elimination on rational data and illustrates correctness on
small inputs. For larger inputs, the paper gives a linear program for each
prefix. Worst-case enumeration has superexponentially many distinct outputs.
Calibration of the interval widths and whole-tree likelihood optimization
remain separate problems.

The Lean draft has eight unfinished proofs. Lean and Comparator compilation
were deferred. The Lean toolchain and Mathlib revision are pinned in
`lean/lean-toolchain` and `lean/lakefile.toml`. The manifest pins transitive
dependencies. OpenAI Codex assisted the research, writing and formalization
under the direction of The-Anh Vu-Le.
