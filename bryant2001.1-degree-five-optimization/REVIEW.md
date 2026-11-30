# Review receipt

## Mathematical review

The coordinating agent independently checked the residual-cube argument and
the four-taxon signature/counting chain. The authoring research agent checked
the exact original source statement and the following delicate points:

- A parent-generating pair must be chosen from the union of **chosen child
  generator pairs**, not arbitrarily from the parent; this guarantees that each
  selected child needs only one additional coordinate.
- Residual sets need not themselves be allowed clusters. The residual lemma
  explicitly allows arbitrary finite `R`.
- Precomputed pair lists are indexed by their union; scanning all input clusters
  separately for every signature would lose the claimed exponent.
- Candidate repetitions are harmless for optimization. Cardinality bounds count
  distinct partitions by an overcount of literal candidates.
- Signed weights and infeasibility are handled by exact maxima with missing
  states, not by initializing all non-singleton optima to zero.
- The broader input hypothesis is rooted weak hierarchy. The paper includes an
  explicit system outside weak compatibility and the checker exercises it.
  Its Lean theorem directly proves failure of the four-taxon split criterion,
  with three actual pair-separating split witnesses.

## Source review

All thirteen Challenge target headers and shared definitions match the proof
library and Solution byte-for-byte after whitespace normalization. No proof
placeholder or added axiom occurs in the library or Solution. Eight Lean files
have module headers; the Challenge has 226 lines and 8,738 bytes. Metadata passes
the official v0.4 schema.

Source review corrected the finite-set membership projection in the Boolean
cube bridge and made induction hypotheses explicit in the pair-generation
proof. The actual pinned Mathlib source was consulted for finite-set counting
and power-inequality lemma names. This is a source audit, not elaboration.

## Computational and visual review

`checks/verification.json` records the exact independent checks. The example CLI
returns score `7/2` and an explicit tree on the non-weakly-compatible input.
The six-page PDF was rebuilt, all six pages were rendered with Poppler, and the
latest rendering was visually inspected. No clipping, overlap, or unreadable
equation/table layout was observed.

## Remaining validation

No Lean compilation, kernel replay, executed dependency-axiom audit,
Comparator/NanoDa run, external Palomar submission or acceptance occurred.
Historical priority and expert peer review remain open. The paper's use of the
published Bryant–Steel tree/DP bridge is explicitly outside the new formal
finite-set layer.

## Distinct cross-review

A separate research agent independently traced candidate completeness and the
`2|U|^5 binom(k,r-4)` count, then checked the transfer to the original
`O(n^4 k + n^2 ||D||)` dynamic program. The degree-five and general fixed-degree
exponents agree. Its scope-coverage finding was resolved by adding the literal
weak-compatibility predicate and its three split witnesses.

The coordinator also checked the residual Boolean-cube patterns independently
of the solver, inspected every rendered manuscript page, and corrected the
standalone dependency manifest and Palomar provenance fields. These are
mathematical/source reviews, not Lean elaboration or human expert review.
