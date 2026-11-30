# Mathematical and source audit

## Scope

The paper's numbered results are matched to declarations in its final table.
The Lean model uses real hierarchy clusters and edge-split sides, not a generic
predicate assumed to have the desired conversion property. Empty clusters are
sentinels retained on both sides of every correspondence. Arbitrary unresolved
common hierarchies are allowed; binary input restrictions remain unchanged by
binary refinement. The standard finite tree representation/refinement and
published rooted AST-LR NP-hardness are external background, clearly named in
the manuscript. Complexity classes and execution of the Python solver are not
claimed as Lean-formalized results.

## Independent review

The stochastic-consensus agent independently checked the hierarchy operations,
the orientation cases, preserved-anchor argument, finite-set APIs and exact
optimum proof. It corrected the side of `Finset.inter_subset_inter_right` in
the restriction proof and a reversed rewrite in the exact-optimal-projection
proof. The mathematical reduction was found sound. The root agent separately
checked the complete-data, unrooted, binary and per-input floor conditions
against Habib's Definition 5 and the rooted source hardness theorem.

## Verification actually performed

- Exact adjacency-tree enumeration through seven leaves, independently compared
  by complete split families and expected double-factorial counts.
- Complete optimum comparison for 34 padded profiles; every maximizing mask
  checked in the retained fixtures.
- 3,780 rootings and 337,080 matching-restriction implications.
- 1,630 common-outgroup budget comparisons against exhaustive rooted searches.
- Valid certificate acceptance and deliberately corrupted certificate rejection.
- Static proof-hole/axiom scan, Challenge/Solution/source correspondence,
  metadata schema and archive manifests (recorded by the packaging checks).
- PDF rendering and visual inspection.

Lean compilation, the executable axiom audit, kernel checking, Comparator,
NanoDa, external Palomar submission, and human peer review were not performed.
The package is a reviewed draft, and source review cannot establish elaboration
or kernel acceptance. `Claimed` describes the mathematical scope asserted.
