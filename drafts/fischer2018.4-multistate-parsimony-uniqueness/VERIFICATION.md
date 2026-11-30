# Verification and theorem correspondence

## Completed checks

- Independent mathematical review of the split count, exact cut model,
  singleton/deletion characterization, and multiplicities.
- Source review against Mathlib commit
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`; no Lean process was used.
- Independent graph/Fitch, direct-extension, and split-deck checks in
  `checks/results.json`.
- Exhaustive actual edge-subset minima against Fitch: 22,140 comparisons on
  every observed-state partition of all 123 labelled binary trees on four to
  six taxa; 55,776 edge subsets enumerated. All 5,199 score-two partitions had
  two or three blocks. Results are in `checks/multicut_results.json`.
- Independent checks of the 1,024 four-cell assignments, 32 five-taxon sides,
  100 pairs of two-element sides, and 1,024 subsets of two-element sides. The
  rank-fourteen classification yields exactly fifteen systems.
- Exact-source synchronization of shared definitions, all 46 target
  signatures, and full proof text between the library and standalone bundle.
- Textual exclusion of `sorry`, `admit`, `axiom`, and `native_decide` outside
  the deliberate Challenge placeholders.

Source review does not establish Lean elaboration or kernel acceptance. The
finite `by decide` certificates are draft proof text, not recorded kernel
runs. No native decision procedure is used in these proofs.

## Main mathematical-to-Lean map

| Paper component | Declaration(s) | Scope |
| --- | --- | --- |
| Three repairs and repaired-split equivalence | `at_most_three_repairs`, `repaired_iff` | Compatible finite subset systems |
| Split-deck bound and equal-deck symmetry | `split_deck_lower_bound`, `witness_card_symmetry` | Finite combinatorics |
| Unique singleton and orientation accounting | `singleton_partition_fiber_le_two` | Literal finite partitions |
| Score-gap accounting | `binary_loss_bound`, `ternary_gain_bound`, `score_gap_bound` | Intermediate local score interface |
| Missing-side/internality/validity facts | `missing_deck_valid`, `missing_internal_of_terminals`, `missing_positive_of_equal_rank` | Derived from terminals, proper sides, equal rank and distinctness |
| Unrestricted minimum and attained minimizers | `multicut_minimizer` | Literal subsets of displayed cuts, no score cap |
| Binary score one and ternary lower bound | `binary_multicut_one_iff`, `ternary_multicut_lower_transfer` | Derived from actual cut separation |
| Singleton score two exactly for deletion keys | `singleton_ternary_multicut_two_iff` | Compatible cuts and concrete Boolean cells |
| All intermediate score fields instantiated | `multicut_local_scores` | No external score-table assumptions |
| Score-two partitions have two or three blocks | `multicut_two_partition_size` | Compatible two-cut cell count |
| Partition alphabet labellings | `partition_labelling_count`, `binary_partition_labelling_count`, `ternary_partition_labelling_count` | Cardinalities of injections into the alphabet |
| Five-taxon classification and transport | `five_system_classification`, `five_witness_structural`, `five_witness_certificate_relabel` | Structural rank-fourteen systems on arbitrary five-element taxon types |
| Theorem 5.1, final exact-minimum-cut recovery | `multicut_recovery_binary_rank` | Structural split properties, binary rank and equal deck rank only |
| Corollary 5.2, weighted low-score additions | `low_score_additions_nonnegative`, `positive_gap_with_additions` | Arbitrary nonnegative real weights |
| Quartet failure and low-score cancellation | `quartet_exact_gap`, `quartet_at_most_two_tie` | Concrete Fitch patterns |

The final theorem's full hypotheses are printed in the paper. The earlier
`multistate_recovery_local` theorem is retained as an intermediate theorem;
its `LocalScores` fields are now constructed from `multicutScore`.

## Remaining representation bridges

The following are mathematical paper arguments or classical representation
facts, **not** primitive-graph Lean theorems in this draft:

1. A binary graph tree gives a proper, compatible, complement-closed full
   oriented split system, contains every terminal split, and has `4n−6` sides.
   Distinct labelled binary trees have different split systems. Once the
   systems are different and of equal rank, nonempty difference is now proved.
2. Leaf deletion and degree-two suppression give erasure-deck rank `n(4n−8)`
   when empty/full sides are included. Equal deck rank remains explicit in
   the formal theorem.
3. Graph vertex-extension parsimony equals the exact minimum of separating
   displayed cuts. The paper proves both inequalities: changing edges
   separate states; after separating cuts are deleted, each leaf-containing
   component has a single state and can be extended constantly.
4. Reindexing the literal functions `α → Fin r` by their state partitions and
   injective alphabet labellings, including the double orientation of binary
   sides, identifies the entire alignment sum with `multicutLabelledDifference`.
   The per-partition labelling counts and the two-/three-block restriction are
   now proved; the whole finite-sum bijection is still outside the draft.
5. An unresolved competitor has a binary refinement different from the source,
   and refinement cannot increase any character's score.
6. Constants and terminal patterns contribute zero quartet difference; the
   source internal split is the sole additional nonzero low-score pattern.
   This identifies the concrete quartet cancellation with the full alignment.

Missing-key validity, low-score characterizations, five-taxon classification,
and arbitrary relabelling are **no longer outstanding bridges**. No supplied
score oracle, capped surrogate score, or hidden global-optimality premise is
used by the final theorem.

## Multiplicity audit

`missing S U` has `2d` oriented sides. `witnesses U S` has `2W` source-only
oriented deletion keys. The incidence count is `(n−3)·2d ≤ 2·2W`, hence
`2W ≥ (n−3)d`. The preimage bound for erasure and the two orientations of a
singleton partition are different factors. The final labelled difference is
`choose(r,2)·(b + 2(r−2)c)`, with `b ≥ −2d` and `c ≥ W`.

## Not performed

Lean compilation/elaboration, `#print axioms`, Comparator, NanoDa, external
Palomar submission, human peer review, and an exhaustive priority review.
The prepared commands and configured permitted axioms do not certify that
these checks ran. The paper/PDF and metadata validation are recorded separately
in `checks/package-audit.json` after final packaging.
