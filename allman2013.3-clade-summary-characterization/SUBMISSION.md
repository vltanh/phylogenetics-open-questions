# Palomar draft submission

The submission project root is `lean/`. The source archive `submission.zip` includes this entire question directory, the paper, checks, examples, and the repository license.

| Entry | Path relative to `lean/` |
| --- | --- |
| Canonical definitions | `CladeSummary/Defs.lean` |
| Proof entry point | `CladeSummary.lean` |
| Independent Challenge | `palomar/CladeSummary/Challenge.lean` |
| Matching Solution | `palomar/CladeSummary/Solution.lean` |
| Comparator configuration | `palomar/CladeSummary/comparator.json` |
| Formalization metadata | `palomar/CladeSummary/formalization.yaml` |
| Pinned dependency files | `lean-toolchain`, `lake-manifest.json` |
| Source checks | `scripts/check_package.py` |
| Optional later axiom inspection | `scripts/Audit.lean` |

The 11 Challenge targets import only canonical definitions. Intentional proof holes occur only in the Challenge. The Solution imports the proof development, never the Challenge, and repeats the same statement headers.

**Review status:** mathematical and source review plus independent exact checks are complete for this draft. Lean compilation, kernel acceptance, executed axiom inspection, Comparator, NanoDa, and external submission have not been performed. The package is prepared for those later steps; it is not an acceptance report.

The project pins Lean and Mathlib to `v4.37.0-rc1`. In a later verification environment, enter `lean/`, obtain the pinned dependencies, and run `lake build`. Only after a successful build, run `lake env lean scripts/Audit.lean` and the Palomar Comparator using the configuration above. These commands are instructions, not a record of execution.

The manuscript and README state the exact theorem scope, paper-to-Lean correspondence, and external mathematical background. `MANIFEST.json` records source-file hashes; `checks/source_review.json` records the separate static checks. Neither substitutes for kernel validation.
