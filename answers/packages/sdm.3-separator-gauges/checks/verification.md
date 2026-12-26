# Verification record

Executed 29 November 2026:

- `python checks/verify.py`: passed exact Fraction calculations for 2–8 spokes, including independently traversed binary-tree graphs, source normalization, the **original** weighted-variance objective, completeness, metric inequalities, strict four-point violations, and calibration without supplying the true rates.
- Raw incidence systems were built from the actual panels and source matrices, not from the theorem's reduced variables. SymPy exact ranks for 2–6 spokes were 22, 32, 42, 52, and 62, giving nullities 1, 2, 3, 4, and 5. Explicit satellite translations span those nullspaces.
- Ten-taxon metric checks passed at offsets 0, 1/1000, 1/2, and 1. The paper's arbitrarily small rational family follows from its convex-combination proof draft.
- One nonproportional noisy-input check perturbs a core pair and the satellite pair independently: the literal original weighted score remains exactly `5/24` under a nonzero normalized translation, every repeated source value is unchanged, and unrepeated distances change.
- `python lean/scripts/check_sources.py`: passed all 30 signatures and import-separation checks; found no proof holes or custom axioms in proof modules or Solution.
- `formalization.yaml`: validated against the v0.4 JSON schema.

Not executed: Lean compiler, dependency installation, Lean kernel axiom audit, comparator, Nanoda, or Palomar submission. The finite exact checks do not certify the Lean source's elaboration.

Machine-readable arithmetic results are in `results.json`. The exact calibrator example is in `example-input.json` and `example-output.json`.
