# Statement map and proof scope

The paper and Lean use the literal generalized SN-set condition: for two inside taxa and one
outside taxon, every input shape must be the resolved shape joining the two inside taxa.
Multiple shapes on a support are allowed. Singletons and the universe are SN-sets; the empty set
is allowed only as a closed set for intersection-defined closure.

The Lean representation is a finite set of ordered shape records. The first two entries of a
resolved record form its unordered cherry. `compatible_resolved_swap`,
`compatible_star_swap`, and `compatible_star_rotate` establish the harmlessness of record
orientation. The executable table uses canonical records and one four-bit mask per support.
`Valid` explicitly requires three distinct taxa in the given finite universe. `Dense` requires
at least one record on every support.

| Paper statement | Canonical Lean declarations |
| --- | --- |
| Proposition 2.1 | `expandOne_compatible_iff` |
| Theorem 2.2(a) | `closed_expand_iff`, `sn_expand_iff`, `snFamily_expand` |
| Theorem 2.2(b) | `closure_expand` |
| Theorem 2.2(c) | `valid_expand`, `dense_expand`, `binary_expand` |
| Section 3 correctness transfer | `transport_binary_engine` |
| Lemma 4.1 | `dense_mono`, `valid_insert`, `agreesOn_insert_of_unqueried`, `not_closed_insert_star` |
| Theorem 4.2 | `every_crossing_probe` |
| Lemma 4.3 | `crossings_card` |
| Theorem 4.4 | `crossing_probe_lower_bound` |
| Corollary 4.5, finite construction | `chooseCompatible_compatible`, `chooseCompatible_support`, `chooseCompatible_distinct`, `baseline_closed`, `baseline_valid`, `baseline_dense`, `dense_hard_family` |

Every listed declaration has a complete proof script. Fourteen principal targets are copied into
an independent Mathlib-only Challenge and an independent Mathlib-only Solution. The Solution
contains all proofs and does not import the Challenge or the canonical library. The synchronizer
checks exact copies of definitions, target headers and proof source after namespace normalization.

## Credited mathematical foundations and implementation boundary

The upper algorithm uses Jansson–Nguyen–Sung (2006), Section 3.1: for dense binary triplets the
pair graph's SCCs correspond to closed sets, the condensation encodes reverse inclusion, and
there are at most `2n−1` SCCs. This theorem is an **explicit premise** of
`transport_binary_engine`. The note neither asserts it as a new axiom nor claims to re-formalize
that published graph theorem. Two-pass DFS, the implicit adjacency implementation, complexity
accounting, and the standard adaptive-transcript interpretation are proved/explained in prose
and checked computationally where appropriate; no Python refinement or machine-cost formalization
is claimed.

The formal adversary defines `DeterminesClosed` as an information certificate: every valid dense
table agreeing on the inspected supports must have the same closedness answer. An exact
deterministic algorithm's actual transcript has this property. Theorems prove that such a
certificate contains all crossing supports, count them bijectively and provide dense valid
instances for all disjoint block sizes. This is a finite mathematical lower bound, not an assumed
algorithmic-hardness premise. The asymptotic specialization to balanced block sizes is elementary
arithmetic outside the formal targets.

`closure_expand` identifies the intersections of all closed supersets; it is not a circular
assumption that an execution terminates or returns that intersection. The original Huber–Moulton–Wu
Corollary 5.7 identifies network LSA-closed sets with the generalized SN-sets. That network bridge
is cited background, not a newly formalized graph theorem.

## Verification status

All review here is mathematical/source-level. Lean compilation, executable axiom audit, Comparator
and NanoDa were not run. `Audit.lean` is supplied as an enforcing follow-up check and is not evidence
that kernel replay already occurred. The principal finite statements and their premises match the
paper; the surrounding published/algorithmic foundations are precisely the boundary described above.
