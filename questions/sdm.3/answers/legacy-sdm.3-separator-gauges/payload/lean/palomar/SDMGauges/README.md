# Prepared Palomar source package

There are 30 targets in `comparator.json`. `Challenge.lean` imports only `SDMGauges.Defs`; the definitions module imports Mathlib and no project proof module. `Solution.lean` imports the completed source proof development. Their theorem signatures match exactly under the source check.

The project pins Lean and Mathlib to `v4.37.0-rc1` with the reference layout's manifest. Run any later Lean/Palomar processing from the `lean/` project root and use this directory's comparator configuration. `scripts/Audit.lean` contains the requested main-target axiom queries. The manuscript path in the metadata resolves to `../../../docs/paper.tex`.

**Status:** source-reviewed and uncompiled. The submission has not been sent. Kernel elaboration, axiom inspection, comparator execution, and acceptance remain pending. All `sorry` terms are intentional Challenge holes; there are none in the proof modules or Solution. The named standard axioms are permitted dependencies, not a completed audit report.
