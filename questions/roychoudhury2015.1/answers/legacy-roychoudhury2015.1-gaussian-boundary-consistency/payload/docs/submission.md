# Palomar submission notes

**Question status: Partial — `roychoudhury2015.1`.**

The package is prepared for submission as an **uncompiled proof draft**. It contains the reference layout's manuscript, library, independent Challenge, Solution, comparator configuration, metadata, and reproducible checks. It has not been submitted to Palomar by this work.

| Item | Path |
| --- | --- |
| Paper | `docs/paper.pdf` |
| Paper source | `docs/paper.tex` |
| Public library entry | `lean/GaussianBoundary/Main.lean` |
| Independent target module | `lean/palomar/GaussianBoundary/Challenge.lean` |
| Implementation wrappers | `lean/palomar/GaussianBoundary/Solution.lean` |
| Comparator configuration | `lean/palomar/GaussianBoundary/comparator.json` |
| v0.4 metadata | `lean/palomar/GaussianBoundary/formalization.yaml` |
| Reproducible statement audit | `lean/scripts/sync_challenge_defs.py` |
| Prepared axiom inspection | `lean/scripts/Audit.lean` |
| Independent computations | `checks/verify.py` |

There are 43 independent targets. The Challenge imports only Mathlib and carries an identical copy of the definitions. Its placeholders are intentional. The library and Solution contain complete proof source without `sorry`, `admit`, custom axioms, or `native_decide`. The comparator permits only `propext`, `Quot.sound`, and `Classical.choice`; this is a configured requirement, not a completed kernel audit. `enable_nanoda: true` requests a future validator step; NanoDa was not run.

Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. Neither Lean nor Lake was executed. Compilation, kernel checking, Comparator, NanoDa, and the axiom audit remain unperformed. Metadata schema validation, exact signature/definition comparisons, independent mathematical/source review, numerical/rational checks, and PDF rendering are recorded separately in `verification.md`.

The exact unresolved catalogue scope must accompany any submission: full original `κ`/tree-metric matching, the relevant identification statement, and exact attainment if required. Theorems establish Gaussian covariance/mean consistency and the stated concrete cone/distance results; they do not certify every parameter of the unavailable original model.
