# Verification record

Date: 2026-11-29. Status: **source-reviewed, uncompiled draft**.

## Executed checks

- `python3 checks/verify.py`: passed 300 general weighted-partition instances
  with 3,150 subset-minimum comparisons, and 301 raw-triplet inputs against
  literal rooted nonbinary trees. All 3,020 trees on one through six taxa are
  enumerated by the independent checker. Feasible triplet sets through four
  taxa are exhaustive; larger inputs are sampled. Incompatible inputs and
  reconstructed witnesses are included.
- `python3 checks/check_sources.py`: passed 22 complete independent
  Challenge/Solution signatures, both copied definition modules, pinned
  Mathlib revision, and the proof-hole scan outside Challenge.
- The metadata validates against the official `formalization.yaml` v0.4
  JSON schema obtained from the Mathlib initiative repository.
- PDF compilation succeeded with pdfLaTeX; all five pages were rendered and
  visually inspected. No overfull box or unresolved reference remains.

## Independent source review

A separate research agent reviewed the root-child recurrence, nonnegative
bounded-degree argument, exact radix evaluation, signed Möbius truncation,
residual-block reconstruction, and total O*(3^n)/O*(2^n) accounting. It found
the mathematical algorithm sound under the cited tree characterization.

That review identified a missing explicit finite padding bridge. The source
now proves representative-slot padding, unpadding into disjoint nonempty
blocks, the proper-child boundary, preservation of the cost sum, and the direct
coefficient equivalence to unordered root partitions. These results are
included among the 22 Palomar targets. The review also found and corrected
the Mathlib coefficient API name to `Polynomial.finsetSum_coeff`; the primary
agent inspected the corrected declaration in the pinned source.

The primary agent separately reviewed the added bridge and generated complete
signatures. An earlier named-argument delimiter error in the generator was
fixed before the final package was produced. Source synchronization is an
exact textual check and is not represented as a Lean parser or kernel check.

## Explicitly unexecuted stages

Lean elaboration and compilation, kernel replay, the compiled dependency
audit, Comparator, and NanoDa were not run. The `Audit.lean` script and
Comparator configuration are supplied for those stages. The permitted
standard axiom set is not an executed dependency report.

The reference implementation is not extracted from Lean. The raw-tree
characterization is cited background; program semantics, radix execution,
and bit complexity remain paper-level reasoning checked by independent
examples. There is no claim of independent human review, original-author
endorsement, exhaustive priority verification, or Palomar submission.
