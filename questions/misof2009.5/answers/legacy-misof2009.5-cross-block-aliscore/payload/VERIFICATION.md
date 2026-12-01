# Verification record

The pinned Lean build passed. All 25 Solution targets passed the axiom audit. The notes below describe the checks at initial draft preparation.
## Executed

- `python3 checks/verify.py`: passed 1,680 actual binary median lists; 1,024 literal unordered all-pairs imbalance profiles; 1,560 score matrices for the row/column/joint-duplication criterion; 7,075 independent literal-copy and inverse-weight calculations; 3 invalid-input rejections.
- The checker constructs explicit repeated score lists, independently of the closed-form weighted mean. It checks the mixed-duplication count from actual copies. The matrix `[[1,-1],[-1,1]]` demonstrates why checking only separate row and column duplications would be insufficient.
- The supplied CLI example and an asymmetric rational 4-by-5 matrix with nonuniform class multiplicities pass. Changing supplied within-group scores leaves the selected output unchanged; inconsistent declared score clones are rejected.
- `python3 lean/scripts/sync_challenge_defs.py --check`: 25 targets, identical definitions/signatures, identical Solution proof replay, no implementation admissions or custom axiom declarations.
- Official formalization metadata v0.4 schema validation is part of the package checks.
- The five-page paper was compiled with pdfLaTeX, rendered with Poppler, and every page visually inspected. No unresolved references, overflow, clipping, or unreadable mathematical text remained.
- Two additional agents independently reviewed the deterministic mathematical statements and source-level Lean correspondence. The coordinating agent identified a finite-sum tactic-order issue, which was corrected by an extra factorization rewrite before packaging; the other reviewing agent found no further mathematical, correspondence, or source-level defect.

## Not executed

Lean compilation and elaboration, Lean kernel checking, runtime `#print axioms`, Comparator, NanoDa, and external Palomar submission were **not run**. “No admissions” is a static source observation, not a kernel verification claim. The formalization may require elaboration repairs during submission validation.

## Fidelity boundaries

- The proofs use exhaustive cross-pair aggregation, not an unmodeled random subset. Monte Carlo pair selection and subsampling remain external.
- The Lean binary median is the literal two-middle-index formula on a sorted list of negative entries followed by positive entries; it is not a redefinition of a negative median as the desired inequality.
- The full clone-invariance theorem uses positive integer multiplicities. Its bridge explicitly verifies the one-row, one-column, and joint-duplication sums. The inverse-weight theorem sums over literal `Fin (m i)` and `Fin (n j)` copy indices.
- Source classes are exact score classes. The utility validates equality within every declared class pair. Theorems do not cover changing pair scores caused by independent Monte Carlo runs, approximate sequence clusters, or a biological dependence model.
- The Python implementation's equivalence to Lean is checked by exact examples and source review; a formal program-refinement proof is not included.

The numbered paper-to-Lean table is in the paper, and a machine-readable mapping is in `lean/palomar/CrossBlock/formalization.yaml`.
