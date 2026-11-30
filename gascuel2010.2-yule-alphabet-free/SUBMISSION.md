# Palomar review package

The source-reproduction package follows the project's Fischer fixing-taxon layout. It includes the manuscript, finite Lean proof targets, independent Challenge/Solution, comparator configuration, v0.4 formalization metadata, pinned Mathlib, exact checks and an audit of missing probability/ODE formalization.

**Ready for finite-target review, not yet an end-to-end formalization of the Yule theorem.** Before reporting Palomar success, the recipient must compile, inspect the axiom printout, run Comparator and NanoDa, and formalize or explicitly accept the classical stochastic/differential interfaces listed in COVERAGE.md.

```
python3 checks/verify.py
python3 lean/sync_targets.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
```

The last two commands were intentionally **not run** in this draft. The challenge holes are intentional; neither library nor Solution files use `sorry` or new axioms. No external service submission or acceptance has occurred.

The deterministic `submission.zip` contains the PDF, manuscript, source, ten-target Challenge/Solution, metadata, exact checker, and manifest, but has **not** been externally submitted. The all-time ODE comparison remains a mathematical proof in the paper and is not a Lean target.
