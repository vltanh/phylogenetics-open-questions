# Review and validation record

**Source-reviewed, uncompiled draft.** No executed Lean kernel, transitive
axiom audit, Comparator/NanoDa, human specialist review or external submission.

## Completed by the developing agent

- Derived the actual single-lineage conditional-parent CF map and checked it
  against the published coalescent/identifiability formulas.
- Proved necessity and constructive sufficiency of the explicit quadratic
  certificate, including all-zero and partially-zero internal-edge strata.
- Checked the full collapsed fiber, pivot independence, and the positive
  normalized algebraic-but-infeasible example.
- Compared finite-interval product, product-order, division and finite-vector
  proof APIs against Mathlib commit
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Exact calculations pass 1,073 model instances, 126,360 raw CF coordinates,
  141,098 polynomial equations, 988 identified and 85 collapsed instances,
  340 alternative collapsed-fiber witnesses, 140 normalized table mutations,
  five invalid-domain boundary examples and four malformed-input guards.
- An independent literal-tree first-coalescence implementation agrees on
  5,030 quartet laws, rather than only testing the recurrence implementation.

## Packaging checks

The source synchronization script copies every definition and full proof into
an independent Solution importing only Mathlib. It also checks all 22 exact
statement headers. The static validator scans library/Solution admissions,
dependency pins and official v0.4 metadata. These checks do not establish
elaboration or kernel correctness.

## Independent source and document review

The coordinating agent independently checked the paper, model definitions,
reconstruction and final theorem source against each other and found no
mathematical gap. The coordinating agent then independently reviewed the
necessity and helper proofs, the certificate executable and the separate
coalescent enumerator, and reran the exact and static checks successfully.
The complete six-page PDF was rendered and visually checked;
no clipping, overflow or unresolved references remain. Static validation
passes all 22 exact target signatures, the official metadata schema and pins.

## Pending before external use

Elaborate all Lean sources, execute the prepared
axiom audit and strict Comparator/NanoDa validation, and obtain specialist
mathematical/novelty review. The CF formula interpretation and Python program
boundaries are explicit in `docs/COVERAGE.md`.
