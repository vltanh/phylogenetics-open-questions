# Proof and verification scope

Let the strictly increasing quartet indices record each four-set once. For a tree, the resolution code records the split induced on those labels. A complete rooted binary presentation can be made by subdividing an edge of an unrooted binary tree. A separating edge or its two orientations witnesses the same quartet resolution.

| Lean declaration | Scope |
|---|---|
| `signed_triplets`, `signed_quartet` | The positive and negative rooted gadgets have equal rooted-triple margins and the indicated signed quartet margin. |
| `five_taxon_block` | The five-taxon trees enumerated by their central leaf and cherry pairings have nonnegative score only at the all-zero resolution word. |
| `combined_margins` | A coefficient-weighted sum of the local margins yields the target score table centered within each quartet. |
| `moment_curve_basis` | The augmented Vandermonde matrix of four distinct moment-curve parameters has nonzero determinant over a field. |
| `realized_rank`, `realized_score_difference`, `realized_witness` | If the given multiset realizes the target margins, its strict local orders and total score comparisons agree with the target table. A unique all-zero middle-rank maximizer transfers to the tree profile. |
| `profile_size_bound` | The aggregate coefficient budget and the per-copy balancing bound give the stated polynomial bound. |

The manuscript proves that the five-taxon enumeration is exhaustive, the overlapping blocks force an ordered caterpillar, and the rooted gadget extends to complete trees outside its four labels. It proves that affine restrictions give a balanced positive profile through any prescribed topology, and combines these profiles with the signed gadgets. The executable checks enumerate complete trees at small orders, calculate exact realized frequencies, and test the affine orbit permutation argument on finite fields.
