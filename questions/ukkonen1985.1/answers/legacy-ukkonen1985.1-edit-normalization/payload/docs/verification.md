# Verification record

Verified on 2026-11-29 with Lean and Mathlib `v4.37.0-rc1`.
Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

- Verified proof/submission source head: `fe54aee9f23047b137fee17119447ca56ba1af4a`.
- [Successful CI job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46279309007/job/141397620845).
- Workflow: `.github/workflows/alignment-lean.yml`, package
  `ukkonen1985.1-edit-normalization`.
- This supersedes the original six-target verification by adding the complete binary classification.

## Checks that passed

| Check | Result |
|---|---|
| All eight proof-library modules | Compiled |
| Independent Challenge and Solution modules | Compiled |
| Challenge definitions versus library model and `BinaryAlphabet` | Exact source match |
| Axiom audit of 29 declarations | Only `propext`, `Classical.choice`, `Quot.sound` |
| Eleven Challenge/Solution target comparisons | Accepted |
| Lean default kernel | Success |
| Nanoda independent kernel | Success |
| con-ron independent kernel | Success |
| Source/package checks | Eleven module headers; size and package gates passed |
| Independent exact-rational witness checks | 512 parameter/witness cases passed locally |
| Final eight-page paper PDF | Every page visually reviewed; no TeX box or reference warnings |

The eleven intentional Challenge placeholders are isolated from the proof library and Solution.
Neither proof-library code nor Solution uses `sorry`, `admit`, `native_decide`, or additional axioms.
Comparator runs the two modules in separate environments and checks their theorem statements
and dependencies. CI preserves the axiom audit and Comparator JSON as workflow artifacts.

## Verified scope

For uniform nonnegative insertion, deletion, and substitution costs `I,D,S`, let
`θ = min(2S,I+D)`. Directed swap costs are independently nonnegative.

- On alphabets with a third letter for every distinct pair, equality for all strings and
  normalization of all finite scripts are equivalent to `τ(a,b) ≥ θ` for every distinct pair.
- On alphabets of at most two letters, both properties are equivalent to `2τ(a,b) ≥ θ`.
- The binary positive direction proves closure under every arbitrary-context edit step by
  structural reductions, then extends through every finite script. It is not inferred from
  bounded searches or an assumed triangle inequality.
- Exact restricted obstructions are `I+θ` for `ab → bca` with distinct `a,b,c`, and `θ` for
  `aab → baa` with distinct `a,b`. The latter unrestricted witness uses the same directed swap twice.

## Audited declarations

All names below are in namespace `EditNormalization`.

- `Basic.compose`
- `Basic.remove_swap`
- `step_normalizes`
- `script_normalizes`
- `witness_costs`
- `witness_lower`
- `witness_attains`
- `separating_script`
- `cheap_swap_obstruction`
- `normalizes_iff`
- `witness_restrictedDistance`
- `distances_eq_iff`
- `uniform_distances_eq_iff`
- `Restricted.insert_target`
- `Restricted.delete_target`
- `Restricted.sub_target`
- `Restricted.swap_after_keep`
- `Restricted.swap_target_head`
- `Restricted.swap_target`
- `Restricted.extend_step`
- `Restricted.extend_script`
- `binary_normalizes_of_threshold`
- `binary_separating_script`
- `binary_witness_lower`
- `binary_witness_attains`
- `binary_witness_restrictedDistance`
- `binary_normalizes_iff`
- `binary_distances_eq_iff`
- `binary_uniform_distances_eq_iff`

## Mathematical and source review

A separate research agent reviewed the original manuscript, definitions, normalization and
witness proofs, and Ukkonen's active-suffix definition and Theorem 6. The same independent agent
also checked all new binary target-edit and overlapping-swap reductions, including relocation
of deleted equal letters and the use of two swaps in the same direction. Neither review found
a mathematical or model-fidelity gap in the stated result. These are AI-assisted reviews,
not human endorsements or novelty assessments. The exact classification remains subject to
further literature review, and Ukkonen's arbitrary-operation-set question remains partial.
