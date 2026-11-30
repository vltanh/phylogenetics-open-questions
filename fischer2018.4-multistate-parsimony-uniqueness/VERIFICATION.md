# Verification and theorem correspondence

## Completed checks

- Hand proof and multiplicity review by the research agent and two other agents.
- Source review against Mathlib commit
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`; no Lean process was used.
- Independent graph/Fitch, direct-extension, and literal split-deck computations
  recorded in `checks/results.json`.
- Exact-source synchronization of the definitions, 24 theorem signatures, and
  complete proof text between library and standalone submission files.
- Textual exclusion of `sorry`, `admit`, `axiom`, and `native_decide` from the
  proof library and standalone Solution. Challenge holes are deliberate.
- PDF generation and visual review; metadata validation against the official
  `formalization.yaml` v0.4 JSON schema.

Source review does not establish Lean elaboration or kernel acceptance. The
finite `by decide` certificates are proof drafts, not recorded successful kernel
runs. No native decision procedure is used in these proofs.

## Mathematical-to-Lean map

| Paper component | Declaration(s) | Scope |
| --- | --- | --- |
| Three repairs and repaired-split equivalence | `at_most_three_repairs`, `repaired_iff` | Literal compatible finite subset systems |
| Split-deck lower bound | `split_deck_lower_bound` | General finite theorem |
| Equal-deck symmetry | `witness_card_symmetry` | Arbitrary equal-cardinality finite decks |
| Unique singleton and two orientations | `singleton_partition_fiber_le_two` | Literal finite partitions |
| Binary losses, ternary gains, quantitative gap | `binary_loss_bound`, `ternary_gain_bound`, `score_gap_bound` | Explicit local score interface |
| `n ≥ 6`, every `r ≥ 3` | `multistate_unique_six` | Explicit compatibility/rank/score hypotheses |
| `n ≥ 5`, every `r ≥ 4` | `multistate_unique_four_states` | Same, without the finite endpoint |
| All fifteen five-taxon trees | `five_tree_count`, `five_witness_certificate`, `five_split_and_deck_counts` | Concrete disjoint-cherry split systems on `Fin 5` |
| Five-taxon recovery | `multistate_unique_five` | Concrete source and competitor split systems plus local scores |
| Canonical source columns and witness map | `canonical_interface_exists` | Score-two filters; literal singleton partition map |
| Exact representation theorem, Theorem 5.1 | `multistate_recovery_local`, `multistate_unique_all` | Every assumption in the paper is explicit |
| Nonnegative weighted additions, Corollary 5.2 | `low_score_additions_nonnegative`, `multistate_unique_with_additions` | Arbitrary real nonnegative weights |
| Quartet score-two failure | `quartet_pattern_certificate`, `quartet_exact_gap`, `quartet_strict_failure` | Concrete Fitch recursion |
| Quartet at-most-two cancellation | `quartet_low_score_certificate`, `quartet_at_most_two_tie` | Concrete internal split and score-two patterns |

## Remaining representation bridges

The mathematical graph theorem is proved in the paper. Its following bridges
are **not** derived from primitive graphs in the Lean draft:

1. Every binary graph tree has a compatible full oriented split system with
   `4n−6` sides, containing all terminal splits; distinct binary trees have a
   nonempty one-sided split difference. This is the classical split representation.
2. Deleting one taxon and suppressing degree two gives a binary tree on `n−1`
   taxa; including empty/full sides gives erasure-deck rank `n(4n−8)`. Hence
   the two full decks have equal cardinality.
3. A missing deck key is valid: its two remaining blocks both have at least two
   taxa. Empty, full, singleton, and cosingleton erasures are shared by all full
   tree split systems.
4. Primitive parsimony scores satisfy the `LocalScores` fields: binary score
   one iff the split is displayed; lower bounds by observed states; and a
   singleton ternary partition is convex exactly when its binary remainder is
   displayed after leaf deletion. The paper supplies the component/extension
   arguments. No global optimality or score-gap conclusion is assumed.
5. Each unordered binary partition has `r(r−1)` labelled realizations, and each
   ternary partition has `r(r−1)(r−2)`; a score-two character uses at most three
   states. These identify the formal score-table sum with the actual full alignment.
6. Every five-taxon binary tree is two disjoint cherries; relabelling an arbitrary
   five-element taxon set to `Fin 5` transports the finite certificate. The finite
   certificate itself is explicit Lean proof text, but the transport is not.
7. Unresolved competitors have a binary refinement different from the source, and
   refinement cannot increase any character's parsimony score.
8. Constants and terminal split patterns contribute zero quartet score difference;
   the only nonzero extra low-score pattern is the source internal split. This
   identifies `quartetAtMostTwoGap` with the full at-most-two quartet alignment.

Consequently, Theorem 5.1 and Corollary 5.2 are the exact formally drafted scope.
The graph statement in Theorem 1.1 and its application in Corollary 1.2 have the
additional mathematical bridges above. Reporting the whole paper as completely
formalized would be inaccurate.

## Multiplicity audit

`missing S U` has `2d` oriented sides. `witnesses U S` has `2W` source-only
oriented leaf-deletion keys. The incidence proof gives
`(n−3)·2d ≤ 2·2W`; hence `2W ≥ (n−3)d`.

The first factor two bounds original sides that coalesce after deleting a leaf.
The second conversion from keys to ternary partitions uses exactly one singleton,
so it has only the two orientations. The binary loss sum is also oriented.
These conventions give
`choose(r,2)·(b + 2(r−2)c)`, with `b ≥ −2d` and `c ≥ W`.

## Not performed

Lean compilation/elaboration, `#print axioms`, Comparator, NanoDa, Palomar
submission, human peer review, and an exhaustive priority review. The prepared
audit and configured permitted axioms are not evidence that those checks ran.
