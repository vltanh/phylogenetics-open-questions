# Palomar package

**Partial answer for `roychoudhury2015.1`.**

| Item | Path |
| --- | --- |
| Paper | `docs/paper.pdf` |
| Paper source | `docs/paper.tex` |
| Public library entry | `lean/GaussianBoundary/Main.lean` |
| Independent target module | `lean/palomar/GaussianBoundary/Challenge.lean` |
| Solution | `lean/palomar/GaussianBoundary/Solution.lean` |
| Comparator configuration | `lean/palomar/GaussianBoundary/comparator.json` |
| Metadata | `lean/palomar/GaussianBoundary/formalization.yaml` |
| Statement generation and audit | `lean/scripts/sync_challenge_defs.py` |
| Axiom audit | `lean/scripts/Audit.lean` |
| Independent computations | `checks/verify.py` |

The independent Challenge imports Mathlib and contains intentional target placeholders. The library and Solution use the permitted standard Lean axioms. See [verification](verification.md) for the toolchain and checks.

The formal statements cover convergence in Gaussian covariance and mean, closed Brownian covariance cones, root-augmented distance convergence and conditional topology exclusion. Exact attainment in the open pendant-length domain and convergence in the original product tree metric lie outside these statements.
