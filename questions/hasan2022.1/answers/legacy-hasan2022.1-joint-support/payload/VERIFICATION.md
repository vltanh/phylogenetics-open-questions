# Verification record

**Status: source-reviewed, uncompiled Lean draft.** This record separates exact
finite-model checks from proof-source review. No Lean elaboration, kernel check,
executed axiom dependency audit, Comparator, NanoDa, external submission or human
peer review has occurred. Checks were run on 29 November 2026 (America/Chicago).

## Exact finite-model checks

Run `python checks/verify.py`. The machine-readable result is
`checks/results.json`.

| Check | Completed |
| --- | ---: |
| Rational finite-state random models | 144 |
| Complete source-state assignments enumerated | 74,872 |
| JC fidelity triples | 125 |
| Two-rate mixture obstruction | 1 |
| Deterministic streaming basis comparisons | 794 |
| Literal global/site three-observation mixture checks | 2 |
| Different-size, differently mapped class fixture | 1 |

The random models have two to four states and two to five vertices, two category
topologies, arbitrary rational stochastic matrices, nonuniform roots, signed real
scores and zero probabilities. For each model the checker independently enumerates
the full nucleotide source law and compares its mean and every covariance entry
with the explicit factor. These comparisons use `fractions.Fraction`, without
Monte Carlo tolerances. The additional fixture uses different vertex counts and
reference-node maps in different classes.

For the streaming implementation, the checker injects every standard basis noise
vector, reconstructs the resulting covariance and compares it with the source
calculation in both mixture modes. This last stage uses floating-point square
roots and an explicit tolerance; it is a deterministic numerical implementation
check, not a proof of numerical stability for arbitrary inputs.

The two-rate example gives exact mismatch means `(15/32, 7/12)` and covariance:

| | Reference 1 | Reference 2 |
| --- | ---: | ---: |
| Reference 1 | 255/1024 | 1/128 |
| Reference 2 | 1/128 | 35/144 |

For three observations its cross-covariance is `1/384` when the rate category is
redrawn per site and `1/128` when one rate category governs the entire alignment.
The checker obtains both from literal class-conditional score-pattern products.

## Source, interface and environment checks

Run `python checks/package.py --interfaces` and `python checks/source_audit.py`.
The audit checks exact shared-definition copying and theorem headers; it does not
parse or elaborate Lean terms. The result is `checks/source-audit.json`.

- Eleven numbered paper results map to 26 target theorems.
- All 28 concrete `def` bodies in the common definitions file are copied
  literally into the independent Challenge, along with its structures and
  instances. No implementation module is imported by Challenge.
- All 26 Solution statement headers exactly match the Challenge and library
  statements. Solution imports the implementation, not Challenge.
- Library and Solution source contain no `sorry`, `admit` or custom `axiom`.
  The Challenge contains exactly 26 intentional statement placeholders.
- Every Lean source uses `module`; public imports and exposed public definitions
  make the interfaces available. Each is below 10,000 lines; Challenge is below
  1,000 lines and 100 KiB.
- Comparator has 26 theorem targets, no unspecified definition targets, and
  NanoDa enabled. Its permitted axiom list is the standard
  `propext`, `Classical.choice`, `Quot.sound`; no actual dependency result is
  asserted without execution.
- The enforcing audit script uses `import all` for every library module and
  Solution, collects declarations by their source module (including private
  helpers), and would reject nonstandard axiom dependencies when executed.
- The pinned environment is Lean `v4.37.0-rc1` and Mathlib
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, matching the reference layout.
- The generated `formalization.yaml` validates against the retrieved official
  v0.4 JSON schema. Additional source audits check Palomar's source-type vocabulary,
  explicit formalizes/independently-proves relationships and omission of unrun
  axiom reports.

## Independent agent review

An independent research agent reviewed `Moments`, `Source`, `Factor` and
`Mixture`, including the actual law-extension moments, all row-pair cases in the
factor extension, score projection, between-class factor and quadratic local
application. It found no substantive algebraic defect or obvious sum-reindexing
issue. The coordinating agent additionally reviewed `Source`, `Replicates`, `JC`
and the manuscript. These are source assessments, not successful compilation.

Review corrected a universe parameter in the finite replicate space, the module
system/visibility port, metadata and comparator details, and the presentation of
the tree application. The formal theorem proves one true-law leaf-extension step;
the conclusion for an arbitrary finite tree is the manuscript's hand induction
from that step and the categorical root identity. There is no typed ordered-tree
fold, index-padding/relabeling theorem, Gaussian probability-space proof, runtime
extraction or Python correctness theorem. These boundaries are stated beside the
paper's claims and in the metadata.

The runtime analysis also accounts for arbitrary repeated reference outputs:
`O(sum_c r² N_c + C r m)`, simplifying to `O(C r² N)` for distinct reference
vertices on trees of at most `N` vertices. Category means are accumulated in one
pass through the conditioned classes.

## Remaining mechanical and scientific gates

The commands in `SUBMISSION.md` describe the remaining Lean build, axiom audit,
Comparator and NanoDa checks. A passing source audit cannot replace them. The
paper PDF was built twice from the included LaTeX; all six pages were rendered at
110 dpi and visually inspected. The final log has no undefined references or
overfull boxes, and the page images show no clipped formulas or table entries.
Priority, suitability for publication, model fitting and empirical placement
support calibration remain unsettled. No benchmark speedup or calibrated
confidence statement is inferred from the finite examples.
