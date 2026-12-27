# Guarantees for stepwise parsimony

Draft answer to [warnow1993.5](../../../questions/warnow1993.5.json).

- [Paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Original formulation and prior work](docs/SOURCES.md)
- [Exact small-tree checker](checks/verify.py)
- [Lean definitions](lean/StepwiseParsimony/Defs.lean) and [draft solution](lean/palomar/StepwiseParsimony/Solution.lean)
- [Standalone Palomar source ZIP](submission.zip) and [checksum](submission.zip.sha256)

Run the finite checks with Python 3. The checker verifies the
five-leaf example, 1,624 binary prefix/full-topology pairs, and 140
weighted ternary approximation instances. The manuscript proves the
general results. The Lean draft uses a finite edge-set graph and
minimizes over ancestral labels separately for each topology. Its
seven target proofs are unfinished. The manuscript's running time and
the minor sharpening by the number of distinct labels are outside the
draft statements. Lean and Comparator compilation were deferred.
The archive includes the toolchain and pinned Mathlib manifest.

Warnow posed the question. The-Anh Vu-Le directed this investigation,
and OpenAI Codex drafted the proofs, numerical checks, manuscript
and Lean statements.
