# Verification and formal fidelity

## Status

This is a **source-reviewed, uncompiled Lean proof draft**. There are no implementation admissions or added axioms. Thirty-three deliberately unproved Challenge declarations define the submission targets; Solution independently imports complete proofs. No Lean elaboration or kernel check, runtime axiom audit, Comparator run, NanoDa run, external submission or acceptance is claimed.

Independent mathematical and source reviews by the parent agent and the `coalescent_histories` agent found no unresolved mathematical or concrete Lean-interface issue. The reviews checked the literal fifteen-cell maps, all inverses, finite and strict domain restrictions, zero-denominator faces, fixed-shape fibre exceptions, rational witnesses and the APIs used in the pinned Mathlib source. This is AI review, not independent human review.

## Paper-to-Lean correspondence

| Paper statement | Complete library targets |
| --- | --- |
| Theorem 1, affine inverse and normalization | `b_decode_encode`, `c_decode_encode`, `p_decode_encode`, `b_encode_mass`, `c_encode_mass`, `p_encode_mass` |
| Theorem 2, full law images | `balanced_closed_image`, `balanced_finite_image`, `balanced_open_image`, and the corresponding `caterpillar` and `pseudo` targets |
| Theorem 2, coordinate images | `balanced_coordinate_image`, `balanced_finite_coordinate_image`, `balanced_open_coordinate_image`, and the corresponding `caterpillar` and `pseudo` targets |
| Theorem 3, constructive recovery | `balanced_reconstruction`, `caterpillar_reconstruction`, `pseudo_reconstruction` |
| Theorem 4, all fixed-shape fibres | `balanced_fibre`, `caterpillar_fibre`, `pseudo_fibre` |
| Proposition 5, strict false positives | `linear_constraints_insufficient`, `polynomial_equations_insufficient`, `algebraic_witness_extended_parameterization` |

All names live in `QuintetImages`. The matching Palomar declarations live in `QuintetImagesChallenge`. `checks/check_package.py` compares all 33 declaration headers byte-for-byte after whitespace normalization across library, Challenge and Solution. `Defs.lean` imports only Mathlib and contains no theorem/lemma assumptions. Challenge imports only this definitions module; Solution does not import Challenge.

The definition of each `Model` is an existential quantifier over three real parameters in the stated domain. Membership theorems prove both directions; they do not assume existence of an inverse or equality to an actual model point. The affine decoder is given by concrete linear forms, not an unspecified oracle.

## Independent executable checks

`checks/results.json` records a passing run of `checks/verify.py`:

| Check | Count |
| --- | ---: |
| Symbolic decoder identities and normalization | 6 |
| Exact domain classifications, including all endpoint combinations | 576 |
| Certified inverse survival-factor intervals | 612 |
| Exact pairwise fibre comparisons | 12,288 |
| Independent complete Kingman distributions | 81 |
| Independently computed topology probabilities | 1,215 |
| Strictly positive, normalized nonmodel witnesses | 2 |
| Distinct labelled positive rooted quintets | 105 |

All numeric model checks use rational arithmetic. The history oracle in `kingman.py` separately enumerates ordered pair mergers, evaluates finite-edge transition weights by partial fractions, creates actual rooted gene trees and suppresses the root to identify their two unrooted splits. It is independent of `model.py`'s closed-form probability formulas. These finite checks support the model bridge; the universal deterministic arguments are in the paper and Lean draft.

The classifier uses exact rational predicates and rational root intervals. The Python program, topology relabeling, counting of 105 templates, interval implementation and logarithmic output are not refined to Lean. Logarithms are approximate display values.

## Explicit foundations and scope

The continuous-time multispecies-coalescent derivation of the published forward maps is cited mathematical input. A probability-space construction of that process is not part of the formal target. The Lean definitions reproduce its scalar maps exactly. This boundary is stated in the paper before the results.

The fibre theorem describes equality within each fixed canonical shape. It does not assert unique rooting on all zero-length boundaries. The balanced `XR=0` fibre has a singleton physical exception at `X=0,R=1`; the paper records it. Positive interior identifiability and the original inverse ratios are credited prior results.

Lean is pinned to `leanprover/lean4:v4.37.0-rc1`. Mathlib is pinned to commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with its dependency manifest included. `formalization.yaml` is validated against the vendored official v0.4 schema. The metadata's `proved` entries mean complete proof source and are explicitly qualified as uncompiled. Runtime axiom checks are supplied in `lean/scripts/Audit.lean` for a future checker.

`checks/package.py` produces a deterministic archive, per-file manifest and archive checksum. The archive includes the paper, implementation, proof targets and dependency pins, and excludes caches and TeX auxiliary files. The PDF was compiled from the included TeX and visually reviewed; this document does not conflate PDF compilation with Lean compilation.
