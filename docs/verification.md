# Verification record

Verified on 2026-11-29 with Lean and Mathlib `v4.37.0-rc1`.
Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

- Verified source head: `e59bc0d89b404fb3030a17695da601f828151826`.
- [Successful CI job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46270689326/job/141370692345).
- Workflow: `.github/workflows/alignment-lean.yml`, package
  `ukkonen1985.1-edit-normalization`.

## Checks that passed

| Check | Result |
|---|---|
| All five proof-library modules | Compiled |
| Independent Challenge and Solution modules | Compiled |
| Challenge definitions versus `Defs.lean` | Exact source match |
| Axiom audit of 13 manuscript results | Only `propext`, `Classical.choice`, `Quot.sound` |
| Six Challenge/Solution target comparisons | Accepted |
| Lean default kernel | Success |
| Nanoda independent kernel | Success |
| con-ron independent kernel | Success |
| Independent exact-rational witness checks | 256 parameter choices passed |
| Final paper PDF | All pages visually reviewed |

The six intentional Challenge placeholders are isolated from the proof library and Solution.
Neither proof-library code nor Solution uses `sorry`, `admit`, `native_decide`, or additional axioms.
Comparator runs the two modules in separate environments and checks their theorem statements
and dependencies. CI preserves the axiom audit and Comparator JSON as workflow artifacts.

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

## Mathematical and source review

A separate research agent read the manuscript, definitions, normalization proof, witness proof,
distance proof, and Ukkonen's original active-suffix definition and Theorem 6. That review found
no mathematical or model-fidelity gap in the stated result. It is an AI-assisted review, not a
human endorsement or a novelty assessment. The exact parameter classification remains subject
to further literature review, and Ukkonen's arbitrary-operation-set question remains partial.
