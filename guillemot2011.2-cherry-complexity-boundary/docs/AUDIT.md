# Independent mathematical and source audit

Date: 29 November 2026 (America/Chicago; 30 November UTC).

## Reviewed result

The review covered the actual-tree nearest-anchor proof, the treatment of duplicated nonanchor labels, the arbitrary-color reconstruction, exact duplication budgets and attained minima, the anchor-only normal form, the cherry cap, the real approximation-factor transfer, and the one-cherry word display/cost bridge. The paper's external complexity deductions and prior-work boundary were reviewed separately.

The coordinating agent and two independent research agents reviewed the mathematics and Lean source. No human peer review, Lean compilation, kernel axiom audit, Comparator or NanoDa execution occurred. This is a source-reviewed proof draft.

## Mathematical findings

The central lower bound is unconditional for actual binary MUL trees. Unique nonanchor taxa select anchor **occurrences** maximizing their LCA depth. The rooted-tree ultrametric inequality proves a strict rank decrease on every monochromatic arc. Each repeated nonanchor taxon receives a separate extra color. The palette has at most `m(z) + sum_u(m(u)-1) = δ+1` colors. No nonanchor taxon is assumed protected.

The reconstruction puts each color class in ascending rank order on an arm terminating at the anchor. Same-color arcs display within an arm; different-color arcs display across the binary backbone. Exactly one anchor occurs per color, every other taxon occurs once, and the cherry count is at most the number of colors. Empty color classes and the empty vertex set are covered by the positive-palette convention.

The exact budget equivalence gives one-duplication hardness with at most two cherries and, through `cherry_cap_iff`, with every fixed cherry cap at least two. The inapproximability deduction applies to common-anchor inputs with unrestricted output shape. Its `N=n+1` label count is correctly absorbed by replacing the source exponent parameter with `ε/2`; no fixed-cherry-cap approximation hardness is asserted.

The word proof handles the final cherry correctly: two later positions with distinct paired labels place the outgroup above that cherry. Separate ordered-pair witnesses can use the earlier outgroup occurrence. The source proves the exact word multiplicities and a local one-cherry shape criterion. The paper explicitly leaves a full arbitrary-caterpillar-to-word isomorphism, classical string/DFVS optimization, finite-DAG interpretation of ranks, and complexity-machine theorems as background.

## Source review and corrections

Reviewers checked the available Mathlib/Lean declarations used for finite maxima, finite subtype cardinalities, merge-sort ordering/permutation, injective mapped counts and noduplicate counts. The following concrete issues were corrected before freezing:

- The nearest-anchor proof now rewrites both appearances of the symmetric LCA depth before linear arithmetic.
- `Option.some_injective` is passed its explicit type parameter.
- `chain_mult` includes addition commutativity and left commutativity to match the actual `List.count_cons` ordering.
- All nine selected theorem signatures have explicit type and typeclass binders; their core, Challenge and Solution signatures match exactly.

The static audit passes: byte-identical shared definitions, nine matched targets, nine intentional Challenge holes only, and no admissions, custom axiom declarations, unsafe declarations or native reflection in core/Solution source. The Comparator configuration allows only `propext`, `Quot.sound` and `Classical.choice`. That is a policy setting, not a measured theorem-axiom result.

## Independent actual-tree checks

`checks/verify.py` was independently written and run by the coordinating agent. It computes display from literal leaf paths and common-prefix LCA depth rather than assuming the graph correspondence.

- 4,830 occurrence-labelled binary tree candidates on an anchor plus four taxa, with zero or one duplication of any taxon. Some candidates coincide after copy identities are forgotten; coverage is exhaustive.
- Nearest-anchor color certificates checked for all 4,830 candidates.
- Every one of the 4,096 loopless digraphs checked against unrestricted, two-cherry and one-cherry feasibility.
- A reconstructed normal form checked for all 4,096 digraphs, including those needing three or four colors.
- All 4,096 triplet profiles on four taxa checked against 10,224 complete caterpillar words of lengths four through seven.

All comparisons passed. The four-vertex dichromatic-number distribution is `543, 3310, 242, 1` for values `1, 2, 3, 4`. Finite checks do not establish the uniform theorem; the actual-tree proofs supply that theorem.

## Packaging and manuscript

The v0.4 metadata validates against the recorded official JSON schema with zero errors. Nine Palomar targets correspond to the manuscript's stated results, including the new real approximation-factor transfer. The six-page PDF was rebuilt after the final mathematical additions and every page was rendered and visually inspected. No overfull-box warnings or visible clipping/overlap remained.

The original common-anchor protected-label construction, acyclic tree-partition identity, and classical MDS/DFVS equivalence are credited explicitly. The historical 213-PR screen found no matching prior MUL-tree package. Novelty still requires ordinary expert review; this package claims an advance on the structural question, not its complete classification.

**Conclusion:** no remaining mathematical, semantic-alignment or obvious source-level blocker was identified. The source remains deliberately uncompiled and has not been externally submitted.
