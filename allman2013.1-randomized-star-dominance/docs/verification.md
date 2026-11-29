# Verification receipt

Date: 2026-11-29. Status: **mathematically and source reviewed draft; Lean uncompiled**.

## Exact computations

`python checks/verify.py` passed using Python 3.12 and SymPy 1.14.0. It uses rational arithmetic and symbolic polynomial identities, not floating-point simulation.

| Check | Count |
|---|---:|
| Recursive-tree kernels versus independent bitmask-clade implementation | 2925 |
| Affine endpoint-sign certificates | 37125 |
| Refined chamber whole-kernel comparisons | 2925 |
| Relabeled kernel comparisons | 37800 |
| Lean target-numerator table entries checked against actual tree inference | 3150 |
| Symbolic full-tree recovery polynomials | 14 |

The checks include nonnegative/unit-mass finite laws, the two shape-specific targets, all kernel output laws, exact gains, balanced equalities, the cone identity, and a heterogeneous-locus negative-gain example of `-54909913/2700000000`. The latter is labeled computational evidence in the paper and is outside the formal theorem targets.

One independent agent implemented a separate bitmask/two-stage UPGMA check of 2700 kernels and reviewed the positivity and polytope argument. A second independent agent used arbitrary-forest recursive cluster merging to check all 3150 stored target numerators, 1575 normalized laws, and 1350 refined-class comparisons. Both reported agreement. Their mathematical/source reviews found no gap; these are agent reviews, not human reviews or executed Lean verification.

## Source correspondence

The shared definition block in `Defs.lean` and the Mathlib-only Challenge is identical. Twenty Challenge/Solution theorem signatures and the Comparator list match. Library and Solution sources contain no proof admission, added axiom, native evaluation tactic, or unsafe declaration. Finite certificates use `decide`; polynomial and inequality steps use standard Mathlib tactics. `checks/verify_sources.py` checks those static properties and the manifest pins.

The finite tree model computes proper clades and MRCA depths from actual trees, the actual six first-pair scores, all three subsequent cluster-average scores, and uniform minimizing-pair tie probabilities. The table is related to those definitions by closed finite statements in the Lean draft; its correctness is also checked independently in Python. There is no hypothesis that assumes the desired risk formula or dominance conclusion.

The chamber proof uses endpoint-sign certificates and affine interpolation, so its claim covers every real normalized numbering, including ties, rather than only sampled representatives. It covers the extra comparison roots `1/3` and `3/4`, which do not produce new output classes. The relabeling bridge covers all 24 leaf permutations and both rooted species shapes.

The `finite Kingman event law → conventional continuous-time MSC` identification is cited mathematical background and is explicit in both paper and metadata. A continuous-time probability-space construction and a formal refinement proof for the Python implementation are outside scope. Every new numbered manuscript statement has a matching Lean proof draft; `docs/lean-map.tsv` lists the declarations.

## What was not executed

No Lean compilation or elaboration, kernel check, actual axiom-dependency audit, Comparator invocation, NanoDa invocation, or external Palomar submission was performed. Consequently the sources may still require elaboration repairs. The prepared audit and allowed-axiom list do not certify actual dependencies. The only intentional placeholders occur in Challenge targets, as required by the submission layout.

## PDF and packaging

The paper was built with two LaTeX passes, yielding seven pages. All seven pages were rendered and visually inspected; cross-references resolve and tables/equations are legible without overflow. The final LaTeX log has no warning or overfull-box message. Build byproducts and Python caches are excluded from the source manifest and deterministic archive. Metadata was checked against the upstream v0.4 JSON schema; source/archive checks do not involve Lean compilation.
