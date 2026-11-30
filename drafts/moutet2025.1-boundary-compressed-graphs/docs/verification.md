# Verification record

The pinned build and standard axiom audit passed for all 16 Solution targets.
Comparator and NanoDa remain pending.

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
dependency versions are preserved. Run `lake env lean scripts/Audit.lean` from
the Lean root to reproduce the transitive axiom printout.

Metadata is validated against the included official v0.4 JSON schema. Validation
of descriptive metadata does not validate the mathematical proof. Exact archive
member bytes and SHA-256 hashes are checked by the reproducible package builder.

## Visual review

The integration rebuilt the PDF from TeX. The six-page version includes the
updated Lean verification status and the two primary references.

## Limits

The independent finite checks exercise the implementation. Published MRP optimality and graph
theorems, concrete datatype instantiation, full runtime/planarity proofs, and
ordinary DAG query refinement are not newly formalized. See `COVERAGE.md`.
