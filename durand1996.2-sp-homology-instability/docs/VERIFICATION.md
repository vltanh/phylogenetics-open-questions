# Verification record

## Completed

- The research agent checked the proof's C-count inequality, global sum-of-pairs lower bound, equality conditions, no-empty-column condition, and labelled residue accounting.
- The coordinating agent independently reviewed the actual finite-matrix semantics, the universal uniqueness argument, the constructions, and the full manuscript. No substantive mathematical discrepancy was found within the stated scope.
- The independent full-lattice dynamic program checks six instances: `(k,n,q) = (2,1,1), (2,4,3), (3,2,1), (3,4,2), (4,3,1), (4,4,2)`. It enumerates every nonempty column-transition mask and records both optimal score and the exact number of optimal alignment paths. All six have the predicted score and exactly one optimal path.
- Direct column checks recover each input word, exclude empty columns, calculate all pairwise costs, and count labelled reference pair recovery. They agree with the formulas.
- All 16 Challenge/Solution target statements and shared definitions are synchronized exactly by `lean/scripts/package_targets.py --check`.
- The proof library and Solution contain no `sorry`, `admit`, `native_decide`, or problem-specific `axiom`. The Challenge intentionally has one theorem placeholder for each target.
- The v0.4 metadata validates against the included official schema. The archive has an exact path/byte match to the source manifest.
- The five-page PDF was built and all pages were visually inspected by the coordinating agent. No clipped or overlapping text was found.

## Not performed

No Lean compilation, Lean kernel check, axiom dependency audit, Palomar Comparator, NanoDa check, external Palomar submission, or human peer review was performed. The formal statements and proof bodies are reviewed **drafts**, not kernel-accepted theorems. The configured axiom audit is provided for subsequent execution; the permitted axiom list is not a measured dependency report.

## Proof coverage

The manuscript's numbered statements are the source proofs' statements. The finite matrix contains actual cells and strictly ordered labelled placements. The global lower bound ranges over every such matrix; no optimization property is a premise of the model. The exact cost and loss ratios are formalized as cross-multiplied integer equalities, with denominator positivity proved separately.

The catalogue question remains partial. No claim is made about evolutionary truth, a fixed stochastic data-generating model, every possible scoring criterion, or the output of every particular approximation algorithm.

## Reproduce

```sh
python3 checks/independent_dp.py
python3 lean/scripts/package_targets.py --check
python3 checks/make_submission.py
python3 checks/package_check.py
```

The package check requires Python packages `PyYAML` and `jsonschema`; the mathematical DP uses only Python's standard library. The bundled schema comes from the official [formalization.yaml v0.4 repository](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/formalization.schema.json).
