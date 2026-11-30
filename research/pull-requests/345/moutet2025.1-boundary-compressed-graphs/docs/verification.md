# Verification record

**Status: source-reviewed, uncompiled draft.** No Lean compiler or kernel,
Comparator, NanoDa, or executed axiom-dependency audit was used.

## Mathematical and implementation checks

The primary oracle in `checks/verify.py` enumerates feasible raw ancestral
alignments and scores parent-filtered deletion runs directly. Gap labels are not
used to determine its optimum. It then checks all marginal graph supports and
the full optimal-set compression bijection, not only score equality.

Recorded result (`checks/verification-results.json`):

| Quantity | Count |
| --- | ---: |
| Input instances | 11,187 |
| Feasible raw extensions scored | 25,892 |
| Optimal raw extensions compared | 16,986 |
| Marginal graph rows checked | 80,122 |
| Inputs with inflated repeated columns | 160 |
| Rejected invalid input cases | 3 |
| Largest coordinate digit count | 101 |
| Largest tested comb leaf count | 2,000 |

The independently authored `checks/independent_review.py` imports neither the
solver nor the gap-rule definitions. It passed 1,097 compressed/expanded input
pairs, scored 7,622 feasible extensions, and compared 1,578 optimal extensions.
Root-agent review also checked the local-rule quotient proof and the source
dependencies; no mathematical blocker was found in the stated scope.

## Formal source checks

`lean/scripts/sync_targets.py --check` verifies 16 exact Challenge/Solution
headers, copied canonical definitions, generated proof wrappers, and Comparator
target names. Its comment-stripped source scan excludes admitted implementation
proofs, added axiom declarations, unsafe proofs, and native evaluation. The
Challenge's deliberate proof placeholders are excluded from that count.

Dependency pins are inherited from the requested reference package:
Lean/Mathlib `v4.37.0-rc1`, Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The root Lake package name is updated;
dependency versions are preserved. The supplied axiom audit is an entry point
for later execution, not an executed certificate.

Metadata is validated against the included official v0.4 JSON schema. Validation
of descriptive metadata does not validate the mathematical proof. Exact archive
member bytes and SHA-256 hashes are checked by the reproducible package builder.

## Visual review

The final five-page PDF was compiled from TeX, rendered with Poppler, and reviewed
page by page. No clipped text, overfull lines, missing references, or broken
equations remained. An orphan bibliography entry was removed before final render.

## Limits

Finite checks and source review do not rule out Lean elaboration errors or
replace the universal mathematical argument. Published MRP optimality and graph
theorems, concrete datatype instantiation, full runtime/planarity proofs, and
ordinary DAG query refinement are not newly formalized. See `COVERAGE.md`.
