# Mathematical and formal scope

In §4 of SCAMPP+FastTree, Chu and Warnow ask why numerical difficulties arise in the large-tree pplacer workflow with RAxML inputs. Supplement §2.2 specifies which trees retain FastTree branch lengths in the RAxML model pipeline, and §4 distinguishes a site-specific CAT rate from the gamma mixture evaluated at each site. The synthetic fixture holds the tree, alignment and exchangeabilities fixed. The CAT control uses rate one at every site. It exercises the single-block layout. [SCAMPP+FastTree](https://doi.org/10.1093/bioadv/vbad008)

At pplacer v1.1.alpha19, `gmix_model.ml` takes the largest `frexp` exponent over all rate blocks at each site. A zero block contributes exponent zero, so it blocks a pull against any negative threshold. The reference recursion uses threshold −50, and pre-placement processing also uses −10. In gPlace 0.1.2 the correction skips exactly zero maxima and leaves an all-zero site unchanged. The two selectors coincide on a nonempty set of positive maxima. [pplacer source](https://github.com/matsen/pplacer/tree/807f6f3b396a1722da38d4670849b3999e41a173/pplacer_src) · [gPlace source](https://github.com/cmc-aau/gPlace/blob/3221b7d891da08e4c2c562bd461430a666eda25e/gplace/engine/csrc/xp.c)

The released gPlace library's `xp_discrete_gamma` returns the category means in the reference scorer for shapes 0.05, 0.1 and 1. The CDF lower bound in the manuscript gives a first cut point of zero at shape 0.05. Eigenvector reconstruction can give nonzero off-diagonal roundoff at rate zero. The cutoff establishes the exact model's identity transition, and the native experiment tests the effect of the scale policy on computed maxima. Historical RAxML inputs and failure traces remain necessary to diagnose individual benchmark failures.

The matched binary replay uses pplacer v1.1.alpha19 and gPlace 0.1.2, and reproduces [the native output](../checks/native-results.txt). Under the gPlace correction, the largest difference from the log-space score at the reported 1,024-tip coordinates is approximately 4.69×10⁻⁸ log units. The independent scorer checks the same coordinates, and placement optimization and large-tree memory use fall outside this comparison.

| Manuscript statement | Lean declaration |
| --- | --- |
| Proposition 1, zero maximum blocks a stock rescaling decision | `GammaScaling.zero_category_blocks_stock` |
| Proposition 1, agreement on positive blocks | `GammaScaling.positive_categories_same_rule` |
| Lemma 2, propagation of an exactly zero vector | `GammaScaling.zero_pruning_absorbs` |
| Lemma 2, exact rescaling of a decoded value | `GammaScaling.shift_preserves_decoded` |
| §3, positivity of a child message | `GammaScaling.positive_pruning_message` |
| Proposition 3, centered finite mixture identity | `GammaScaling.centered_mixture_identity` |

The [axiom audit](../lean/scripts/Audit.lean) reports `propext`, `Classical.choice` and `Quot.sound`. Lean, NanoDa and verified Con-Ron accept the [Comparator](../lean/palomar/GammaScaling/comparator.json) exports. The CDF cutoff, IEEE binary64 trace, executable behavior, and tree and placement statistics are established outside Lean by the stated arithmetic and replay.
