# Source review and correspondence

**Status: source-reviewed, uncompiled Lean draft.** All mathematical targets have explicit source proofs, but successful elaboration, kernel verification, axiom-audit execution and Comparator/NanoDa verification remain pending. No such run is implied by the word “proof” below.

| Paper | Proof source |
|---|---|
| Lemma 1: Fitch/Sankoff and fixed reference context | `Recursion.lean`: `join_sankoff`, `fitch_eq_sankoff`, `fitch_minimum`, `reference_context_score` |
| Lemma 2: all proper projections | `Projection.lean`: explicit `flipEquiv`, `sign_flip`, `proper_projection_bijection`, `proper_marginals_equal`, `histogram_equal` |
| Lemma 3: exact four-state summary recurrences | `Recursion.lean`: `sum_split`, `signed_next_sum`, `plain_next_sum`, pointwise Fitch identities and both statistics recurrences; `Main.lean`: `base_stats` |
| Theorem 4: every batch size n≥4 | `Main.lean`: equal plain statistics, signed triple for n≥5, comb rotation invariant, exact gap formula and `rank_reversal`; n=4 is checked separately by ordinary `decide` |
| Corollary 5: no aggregate score/rank decoder | `Projection.lean`: `signatures_equal`; `Main.lean`: `no_summary_decoder`, `no_summary_rank_decoder` |
| Corollary 6: repeated columns | `Main.lean`: `repeated_rank_reversal`; `Projection.lean`: `evenSum_mul`, `oddSum_mul`; empirical scores and histograms are sums over columns |

## Review performed

The constructing agent checked the column-flip bijection, Fitch cases, sign rotation and the quantitative statement correspondence. The parent and an independent sibling agent reviewed the corrected recurrence, the Sankoff bridge and the actual summary-collision assembly. The sibling also inspected local Mathlib signatures for the finite-product/sum reindexing lemmas used. This is AI source review; no human peer review is represented.

The independent Python implementation evaluates actual labeled trees, uses a separate Sankoff recursion, exhaustively enumerates ancestral assignments for n=4,5 and checks the explicit three-reference context. It also enumerates marginal histograms. The base signed-cost error in the exploratory arbitrary-tree argument was found and corrected; that stronger route is not a result of this paper.

## Faithfulness details

- `Tree` is an explicit binary constructor type with leaf states supplied by character coordinates. The two topology families use each coordinate once; three additional zero leaves form the same reference context in both.
- `sankoff` is an independent dynamic minimum over the two internal-root states. The finite nine-state Fitch identity is proved and then lifted by induction; the DP equality is not assumed.
- The primary summary type is the function giving each single-coordinate-deletion histogram. It is stronger than single-query BPS. Its collision on the two alignments is proved by a bit-flip equivalence.
- The generic `no_gap_decoder` helper takes a collision hypothesis, but the exported `no_summary_decoder` and `no_summary_rank_decoder` instantiate it with the actual proved collision. Neither primary result assumes non-identifiability.
- Exact finite computation uses ordinary Lean `decide`, not `native_decide`. Only the independent Challenge contains intentional theorem holes.
- General all-topology optima, complete posterior distributions, missing-state models and bounded-homoplasy restrictions are outside this draft.

## Pending gates

Run `lake build`, the enforcing `scripts/Audit.lean`, and the comparator before asserting machine verification. Resolve any elaboration/API failures without weakening the statements. The text, proof source and quantitative independent checks must continue to agree.
