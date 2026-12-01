# Palomar review package

The source-reproduction package follows the project's Fischer fixing-taxon layout. It includes the manuscript, finite Lean proof targets, independent Challenge/Solution, comparator configuration, v0.4 formalization metadata, pinned Mathlib, exact checks and an audit of missing probability/ODE formalization.

All 10 finite and algebraic targets passed the pinned build and axiom audit. Comparator and NanoDa remain pending. COVERAGE.md lists the stochastic and differential arguments in the manuscript.

```
python3 checks/verify.py
python3 lean/sync_targets.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
```

The independent Challenge contains the intended placeholders. The library and Solution compile with only standard axioms.

The deterministic `submission.zip` contains the PDF, manuscript, Lean source, ten-target Challenge/Solution, metadata, and exact checker. The separately generated manifest records the archived files and checksums. The all-time ODE comparison is in the manuscript.
